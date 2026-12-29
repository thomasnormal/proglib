import json
import os
import tempfile
import unittest
from unittest import mock

import ci_aggregate
import ci_known_red
import ci_scheduled_issue


def phase(path, name, status="pass", rc=0, items=None, tail=None):
    with open(os.path.join(path, name + ".json"), "w", encoding="utf-8") as output:
        json.dump({"phase": name, "status": status, "rc": rc,
                   "seconds": 3, "items": items or [], "tail": tail or []}, output)


class AggregateTests(unittest.TestCase):
    def test_fast_requires_every_fast_phase(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            report = ci_aggregate.aggregate("push", "success", fast, "skipped", long)
            self.assertEqual(report["status"], "failure")
            self.assertTrue(any(f["item"] == "missing phase result"
                                for f in report["failures"]))

    def test_known_red_phase_is_allowed_by_aggregate(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            for name in ci_aggregate.expected_phases("fast"):
                phase(fast, name)
            phase(fast, "lean-smoke-build", status="fail", rc=1,
                  items=["LeanModels/Sv/Listed.lean"])
            # The ledger's own rows change; the rule under test does not.
            listed = [{"phase": "lean-smoke-build", "item": "LeanModels/Sv/Listed.lean"}]
            with mock.patch.object(ci_known_red, "read_known", return_value=listed):
                report = ci_aggregate.aggregate("push", "success", fast, "skipped", long)
            self.assertEqual(report["status"], "success")
            self.assertFalse(report["failures"])

    def test_complete_green_fast_run_succeeds(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            for name in ci_aggregate.expected_phases("fast"):
                phase(fast, name)
            phase(fast, "lean-smoke-build")
            report = ci_aggregate.aggregate("push", "success", fast, "skipped", long)
            self.assertEqual(report["status"], "success")

    def test_list_of_phase_records_is_read(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            expected = sorted(ci_aggregate.expected_phases("fast"))
            for name in expected[:-1]:
                phase(fast, name)
            with open(os.path.join(fast, "bundle.json"), "w", encoding="utf-8") as output:
                json.dump([{"phase": expected[-1], "status": "pass", "rc": 0,
                            "seconds": 3, "items": [], "tail": []}], output)
            phase(fast, "lean-smoke-build")
            report = ci_aggregate.aggregate("push", "success", fast, "skipped", long)
            self.assertEqual(report["status"], "success")

    def test_unknown_result_shape_is_an_explicit_failure(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            for name in ci_aggregate.expected_phases("fast"):
                phase(fast, name)
            with open(os.path.join(fast, "broken.json"), "w", encoding="utf-8") as output:
                json.dump("not a phase record", output)
            report = ci_aggregate.aggregate("push", "success", fast, "skipped", long)
            self.assertEqual(report["status"], "failure")
            self.assertTrue(any("unknown shape" in failure["item"]
                                for failure in report["failures"]))

    def test_phase_record_missing_status_is_an_explicit_failure(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            for name in ci_aggregate.expected_phases("fast"):
                phase(fast, name)
            with open(os.path.join(fast, "incomplete.json"), "w", encoding="utf-8") as output:
                json.dump({"phase": "incomplete", "items": []}, output)
            report = ci_aggregate.aggregate("push", "success", fast, "skipped", long)
            self.assertEqual(report["status"], "failure")
            self.assertTrue(any("missing required fields: status" in failure["item"]
                                for failure in report["failures"]))

    def test_push_requires_smoke_result(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            for name in ci_aggregate.expected_phases("fast"):
                phase(fast, name)
            report = ci_aggregate.aggregate("push", "success", fast, "skipped", long)
            self.assertEqual(report["status"], "failure")
            self.assertTrue(any(f["phase"] == "lean-smoke-build" for f in report["failures"]))

    def test_timeout_or_cancellation_is_red_without_artifact(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            report = ci_aggregate.aggregate("push", "cancelled", fast, "skipped", long)
            self.assertEqual(report["status"], "failure")
            self.assertIn("job result cancelled", report["failures"][0]["item"])

    def test_new_red_and_known_red_details_are_retained(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long:
            for name in ci_aggregate.expected_phases("fast"):
                phase(fast, name)
            phase(fast, "lean-smoke-build", status="fail", rc=1,
                  items=["LeanModels/Sv/New.lean"], tail=["error: target failed"])
            report = ci_aggregate.aggregate("push", "success", fast, "skipped", long)
            row = next(row for row in report["lanes"][0]["phases"]
                       if row["phase"] == "lean-smoke-build")
            self.assertTrue(row["new_red"])
            self.assertEqual(row["last_error"], "error: target failed")

    def test_scheduled_build_requires_all_target_group_results(self):
        with tempfile.TemporaryDirectory() as fast, tempfile.TemporaryDirectory() as long, tempfile.TemporaryDirectory() as groups:
            for name in ci_aggregate.expected_phases("fast"):
                phase(fast, name)
            for name in ci_aggregate.expected_phases("long") - {"lake-build"}:
                phase(long, name)
            expected = sorted(ci_aggregate.expected_groups())
            for index, name in enumerate(expected):
                with open(os.path.join(groups, name + ".json"), "w", encoding="utf-8") as output:
                    json.dump({"group": name, "phase": "lake-build/" + name,
                               "status": "fail" if index == 0 else "pass",
                               "rc": 1 if index == 0 else 0,
                               "seconds": 7, "items": ["bad.lean"] if index == 0 else []}, output)
            report = ci_aggregate.aggregate("schedule", "skipped", fast,
                                            "success", long, "success", groups)
            self.assertEqual(report["status"], "failure")
            self.assertTrue(any(f["phase"] == "lake-build/" + expected[0]
                                for f in report["failures"]))


class IssueTests(unittest.TestCase):
    def test_issue_body_lists_new_and_known_red_details(self):
        body = ci_scheduled_issue._issue_body(
            {"lanes": [{"phases": [
                {"phase": "lake-build", "new_red": True,
                 "items": ["Foo.lean"], "last_error": "error: bad proof"},
                {"phase": "sv", "known_red": True},
            ]}]}, "abc123")
        self.assertEqual(body, "Commit: abc123\nNEW-RED phases:\n"
                         "- lake-build: Foo.lean; last error: error: bad proof\n"
                         "Known-red phases still red: sv\n")

    def test_issue_lifecycle_opens_updates_and_closes(self):
        calls = []
        state = {"issues": []}

        def request(method, url, token, payload=None):
            calls.append((method, url, payload))
            if method == "GET":
                return state["issues"]
            if method == "POST":
                if url.endswith("/comments"):
                    return {"body": payload["body"]}
                issue = {"title": payload["title"], "state": "open",
                         "url": "https://api.github.test/issues/1"}
                state["issues"] = [issue]
                return issue
            if method == "PATCH":
                state["issues"][0]["state"] = payload.get("state", "open")
                return state["issues"][0]
            raise AssertionError(method)

        old = ci_scheduled_issue._request
        ci_scheduled_issue._request = request
        self.addCleanup(setattr, ci_scheduled_issue, "_request", old)
        failure = {"status": "failure", "failures": [{"phase": "lake-build",
                    "item": "Foo.lean", "rc": 1, "seconds": 42}]}
        self.assertEqual(ci_scheduled_issue.update_issue(failure, "abc", "org/repo", "t"), "opened")
        self.assertEqual(ci_scheduled_issue.update_issue(failure, "def", "org/repo", "t"), "updated")
        self.assertEqual(ci_scheduled_issue.update_issue({"status": "success"}, "ghi", "org/repo", "t"), "closed")
        self.assertEqual([call[0] for call in calls], ["GET", "POST", "GET", "POST", "GET", "PATCH"])


if __name__ == "__main__":
    unittest.main()
