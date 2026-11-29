"""Check the projected depth when a cut reuses existing Goldbach tasks."""

import argparse
import functools
import json
import time
import urllib.error
import urllib.parse
import urllib.request


def check(parent_id: str, child_ids: list[str]) -> dict:
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    @functools.cache
    def read_task(task_id: str) -> dict:
        query = urllib.parse.urlencode({"lemma": task_id})
        request = urllib.request.Request(
            f"https://www.goldbach.tech/api/task?{query}",
            headers={"Accept": "application/json", "User-Agent": "Goldbach-Gleam depth check"},
        )
        for attempt in range(3):
            time.sleep(0.35)
            try:
                with opener.open(request, timeout=15) as response:
                    task = json.load(response)
                if task.get("id") != task_id:
                    raise ValueError(f"Unexpected task returned for {task_id}")
                return task
            except urllib.error.HTTPError as error:
                if error.code != 429 or attempt == 2:
                    raise
                delay = error.headers.get("Retry-After", "5")
                if not delay.isdecimal() or int(delay) > 30:
                    raise
                time.sleep(max(int(delay), 3))

    def longest_from(task_id: str, ancestors: tuple[str, ...]) -> tuple[str, ...]:
        if task_id in ancestors:
            raise ValueError(f"Cycle through {task_id}")
        path = (*ancestors, task_id)
        child_paths = (
            longest_from(child, path)
            for cut in read_task(task_id)["cuts"]
            if cut["status"] == "live"
            for child in cut["children"]
        )
        return max(child_paths, key=len, default=path)

    parent = read_task(parent_id)
    premises = []
    for child in child_ids:
        path = longest_from(child, (parent_id,))[1:]
        premises.append({
            "id": child,
            "projected_depth": parent["depth"] + len(path),
            "longest_path": path,
        })
    return {
        "parent_depth": parent["depth"],
        "takes_cuts": parent["takes_cuts"],
        "premises": premises,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent")
    parser.add_argument("children", nargs="+")
    arguments = parser.parse_args()
    print(json.dumps(check(arguments.parent, arguments.children), indent=2))
