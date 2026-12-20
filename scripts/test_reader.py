"""Offline checks for the reader's GitHub status gate. No pages or badges are written."""
from reader import check_run, REPO


def main():
    # A synthetic record is used only to test the metadata comparison in memory.
    sha = "1" * 40
    fixture = {"id": 1, "head_sha": sha, "status": "completed", "conclusion": "success",
               "path": ".github/workflows/verify.yml", "html_url": REPO + "/actions/runs/1",
               "repository": {"html_url": REPO}, "head_repository": {"html_url": REPO},
               "event": "push", "head_branch": "main"}
    check_run(fixture, sha, 1)
    invalid = {"id": 2, "head_sha": "2" * 40, "status": "in_progress", "conclusion": "failure",
               "path": ".github/workflows/other.yml", "html_url": REPO + "/actions/runs/2",
               "repository": {"html_url": REPO + "-fork"}, "head_repository": None,
               "event": "pull_request", "head_branch": "test"}
    for field, value in invalid.items():
        try:
            check_run({**fixture, field: value}, sha, 1)
        except ValueError:
            continue
        raise RuntimeError("reader accepted a mismatched " + field)
    print(f"Rejected {len(invalid)} mismatches in the GitHub status check")


if __name__ == "__main__":
    main()
