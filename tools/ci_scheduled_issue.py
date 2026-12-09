#!/usr/bin/env python3
"""Open, update, or close the one scheduled full-build CI issue."""

import argparse
import json
import os
import urllib.error
import urllib.parse
import urllib.request


TITLE = "Scheduled full-build CI aggregate is red"


def _request(method, url, token, payload=None):
    body = None if payload is None else json.dumps(payload).encode("utf-8")
    request = urllib.request.Request(url, data=body, method=method)
    request.add_header("Accept", "application/vnd.github+json")
    request.add_header("Authorization", "Bearer " + token)
    request.add_header("X-GitHub-Api-Version", "2022-11-28")
    if body is not None:
        request.add_header("Content-Type", "application/json")
    with urllib.request.urlopen(request, timeout=30) as response:
        return json.load(response)


def _issue_body(report, commit):
    lines = ["Commit: %s" % commit]
    new_red = []
    known_red = []
    for lane in report.get("lanes", []):
        for phase in lane.get("phases", []):
            if phase.get("new_red"):
                target = (phase.get("items") or ["*"])[0]
                new_red.append("%s: %s; last error: %s" %
                               (phase["phase"], target,
                                phase.get("last_error", "")))
            elif phase.get("known_red"):
                known_red.append(phase["phase"])
    if not new_red:
        failures = report.get("failures") or [{"phase": "aggregate",
                                                "item": "missing aggregate report",
                                                "rc": "", "seconds": ""}]
        new_red = ["%s: %s; last error: %s" %
                   (failure["phase"], failure["item"],
                    failure.get("last_error", ""))
                   for failure in failures]
    lines.append("NEW-RED phases:")
    lines.extend("- " + row for row in new_red)
    lines.append("Known-red phases still red: %s" %
                 (", ".join(known_red) if known_red else "none"))
    return "\n".join(lines) + "\n"


def update_issue(report, commit, repository, token):
    api = "https://api.github.com/repos/%s" % repository
    query = urllib.parse.urlencode({"state": "all", "per_page": "100"})
    issues = _request("GET", api + "/issues?" + query, token)
    matches = [issue for issue in issues if issue.get("title") == TITLE
               and "pull_request" not in issue]
    issue = matches[0] if matches else None
    if report.get("status") == "success":
        was_open = bool(issue and issue.get("state") == "open")
        if was_open:
            _request("PATCH", issue["url"], token, {"state": "closed"})
        return "closed" if was_open else "unchanged"
    body = _issue_body(report, commit)
    payload = {"title": TITLE, "body": body}
    if issue:
        if issue.get("state") != "open":
            payload["state"] = "open"
            _request("PATCH", issue["url"], token, payload)
        else:
            _request("POST", issue["url"] + "/comments", token, {"body": body})
        return "updated"
    _request("POST", api + "/issues", token, payload)
    return "opened"


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--token", required=True)
    args = parser.parse_args(argv)
    with open(args.report, encoding="utf-8") as source:
        report = json.load(source)
    print(update_issue(report, args.commit, args.repository, args.token))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
