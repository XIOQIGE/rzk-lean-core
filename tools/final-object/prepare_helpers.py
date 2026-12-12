"""Prepare the two pinned research inputs for BR-1. Never import or run them."""

import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen


API = ("https://api.github.com/repos/higher-category-formalization/"
       "synthetic-and-analytic-higher-categories/issues/comments/")
# Match the independent checks in generate.py. A comment edit cannot update a pin.
INPUTS = (
    (707, 7630089798, "verify_final_object.py",
     "3e4f2d829fdf144fe3e5fcb9983a15e0f39faa4988dcd4441ca5c2b611fc9ce6"),
    (703, 7630452425, "verify_bridge.py",
     "6dcebd17acde014715352e13a717f24c940a64ed7aab05977b7ffa3a635929ad"),
)


def read_comment(number, archive):
    if archive is not None:
        return json.loads((archive / f"{number}.json").read_bytes())
    with urlopen(API + str(number), timeout=30) as response:
        return json.load(response)


def extract(comment, issue, number, digest):
    expected = API.split("/comments/")[0] + f"/{issue}"
    if comment.get("id") != number or comment.get("issue_url") != expected:
        raise ValueError(f"wrong source for comment {number}")
    lines = comment["body"].splitlines()
    start = lines.index("~~~python") + 1
    end = lines.index("~~~", start)
    code = ("\n".join(lines[start:end]).strip() + "\n").encode("utf-8")
    if hashlib.sha256(code).hexdigest() != digest:
        raise ValueError(f"unexpected content in comment {number}")
    return code


def prepare(destination, archive=None):
    if destination.exists():
        raise FileExistsError(destination)
    files = {}
    for issue, number, name, digest in INPUTS:
        comment = read_comment(number, archive)
        files[name] = extract(comment, issue, number, digest)
    # Only fixed filenames and verified bytes can reach the fresh directory.
    destination.mkdir()
    for name, data in files.items():
        with (destination / name).open("xb") as out:
            out.write(data)
        print(f"{hashlib.sha256(data).hexdigest()}  {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory inside trusted scratch space")
    parser.add_argument("--archive", type=Path, help="read <comment-id>.json files offline")
    args = parser.parse_args()
    try:
        prepare(args.destination, args.archive)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
