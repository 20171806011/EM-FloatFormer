# R46 finite replay
- Root dates 4/5/6, window 4: after commit 4, compare remove-date-5 merge with budget 2 vs budget 1, and a drop-to-6 route. Both root-deadline 4 and 5 rows survive useful in first merger; the second must clip later start 5 rather than discard support for root-deadline-4 first column.
- Root dates 4/5/6/9, window 5: after commit 3, merge to 4/9 in one branch and refine budgets without deleting dates in another. At tick 4 a merged group grows by one row synthesized from existing accessible rows, despite retained starts being later than its effective date.
- Shared coefficient assignment across sibling branches, same-time post/pre width distinction, complete legal-test-mask recovery, no user data.
