# Larger exact computations

The large-rank runs use the finite-type KL inversion identity to evaluate \(\mu\) on order-reversed pairs. Full polynomials here are for the original pairs.

| \(t\) | \(n\) | Computed \(\mu\) | Evidence |
|---:|---:|---:|---|
| 3 | 16 | 10 | C++ variants and Warrington’s original C engine agree on the full polynomial |
| 4 | 19 | 14 | Rank-24 top recurrence on original and descended pairs, plus full polynomial from companion solver |
| 5 | 22 | 19 | Rank-24 top recurrence and companion full polynomial |
| 6 | 25 | 25 | Local rank-25 top recurrence on complemented pair, companion modified rank-25 recurrence on original pair |
| 7 | 28 | 32 | Companion rank-28 top recurrence on complemented pair and its inverse |

The companion full polynomials at levels 4 and 5 begin \(1+48q\) and \(1+66q\), matching the all-level coatom formula in [LINEAR_COEFFICIENT.md](LINEAR_COEFFICIENT.md). [Level 4](not included). [Level 5](not included). [Level 6, original pair](not included). [Level 6, complemented pair](not included).

The unmodified wide backend had several slower routes. An original-pair rank-25 batch stopped without reaching level 6, and Warrington’s C engine had no rank-19 result within its cap. The rank-25 complementary calculation completed and was also reproduced by the three-word backend.

The rank-28 local run finished in 438 seconds on the complemented \(t=7\) pair and agreed with the two faster companion runs. The original and complemented \(t=4\) runs in Warrington’s C engine did not complete within their 600-second and 300-second caps, respectively. At \(t=8\) the structural check passed. The exploratory rank-31 coefficient computation was stopped after a few minutes without a value. 
