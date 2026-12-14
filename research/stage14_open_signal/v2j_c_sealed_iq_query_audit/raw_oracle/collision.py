"""Offline exact collision criterion for complete declared decoder observations."""
from hashlib import sha256
import json


def canonical(value):
    return json.dumps(value,sort_keys=True,separators=(",",":"),allow_nan=False).encode()


def evaluate(bytes0,bytes1,view0,view1,query0,query1,gold0,gold1,*,complete_view):
    """Bytes must be the *entire* private view to which the claim applies.

    Do not export bytes, compare only SHA, accidentally drop normally visible
    epoch/metadata, or supply raw arrays to the sealed decoder. An observation of
    completeness is an upstream contract; this function cannot authenticate it.
    """
    if complete_view is not True:
        return dict(status="UNPROVEN_VIEW_SCOPE",exact_collision=False)
    if type(bytes0) is not bytes or type(bytes1) is not bytes or not bytes0 or len(bytes0)!=len(bytes1):
        raise ValueError("byte-complete observation shape")
    if canonical(view0)!=canonical(view1) or canonical(query0)!=canonical(query1):
        return dict(status="DIFFERENT_SCOPE_OR_LATE_QUERY",exact_collision=False)
    equal=bytes0==bytes1
    distinct=canonical(gold0)!=canonical(gold1)
    verdict="EXACT_TASK_COLLISION" if equal and distinct else (
        "SAME_VIEW_SAME_ANSWER" if equal else "DIFFERENT_VIEW_NO_RECOVERY_CLAIM")
    return dict(status=verdict,exact_collision=equal and distinct,bytes_equal=equal,
                different_truth=distinct,visible_bytes=len(bytes0),
                observation_sha256=[sha256(x).hexdigest() for x in (bytes0,bytes1)],
                deterministic_max_balanced_pair_correct=1 if equal and distinct else None,
                randomized_max_expected_balanced_accuracy=.5 if equal and distinct else None)
