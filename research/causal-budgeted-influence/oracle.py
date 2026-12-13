"""Regenerate the complete dependency-free exact record."""
import json
from cube import test_cube
from finite import all_labelled, exact_five, frontier_seven
from window import window_tests


def main():
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled (no -O / PYTHONOPTIMIZE).')
    obj=dict(forced=test_cube(), labelled=all_labelled(), all_to_five=exact_five(),
             near_seven=frontier_seven(), witnesses=window_tests())
    print(json.dumps(obj,sort_keys=True,ensure_ascii=False,indent=2))


if __name__=='__main__':
    main()
