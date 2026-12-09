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
    failure = (report.get("failures") or [{"phase": "aggregate",
                                           "item": "missing aggregate report",
                                           "rc": "", "seconds": ""}])[0]
    return ("Commit: %s\nPhase: %s\nFirst failing target: %s\n"
            "Exit code: %s\nElapsed time: %s seconds\n" %
            (commit, failure["phase"], failure["item"],
             failure.get("rc", ""), failure.get("seconds", "")))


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
