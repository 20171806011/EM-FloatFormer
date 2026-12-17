# Pre-run failures/retests

A synthetic valid BF16 inlet initially failed before READY in two independent runners: Python's `Counter.most_common(1)` lazily imports heapq, and the decoder's audit hook prohibited post-start imports. No RF or G2 observation was used. Select the maximum count directly from Counter.items instead, retaining the exact count 61 and exact byte comparisons. A 61-of-64 unique majority has no tie; tie order cannot affect acceptance. Do not disable the audit hook or add a locator/weight dependency.
