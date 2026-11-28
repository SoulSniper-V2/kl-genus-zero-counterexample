# Normalized R-polynomial — PROVED

For the endpoints of [FAMILY.md](FAMILY.md), the formula is
$$
\widetilde R_{x_t,w_t}(z)=z^{2t+5}(1+z^2)^{t+1}\qquad$t\ge0$.
$$
The proof below expands the arguments flagged in an independent referee report (§5.3, not included).

Take the lexicographic order on the position pairs $(i,j)$ with $i<j$. In type A the rank-two convexity test for a reflection order is betweenness of $(i,k)$ between $(i,j)$ and $(j,k)$ for each $i<j<k$. The other rank-two subsystems have only two positive roots. Thus this is a reflection order. A directed Bruhat edge from a word $u$ swapping $i<j$ exists exactly when $u_i<u_j$. Its length increase is one plus twice the number of intervening entries strictly between those values. Dyer’s formula sums $z^{\#\text{edges}}$ over increasing paths. [Dyer, *Hecke algebras and shellings of Bruhat intervals*](https://www.numdam.org/item/CM_1993__89_1_91_0/).

In such a path the first coordinates of the labels occur in weakly increasing order. At the start of coordinate $i$, every earlier coordinate is final. If $u_i=w_i$ there must be no swap, and if $u_i>w_i$ the path cannot finish. Otherwise let $j$ be the current position of $w_i$. The last edge at this coordinate must use $(i,j)$, since swaps strictly increase the active value. Before that edge the choices are exactly increasing subsequences in value of the entries at positions $i<k<j$ with $u_i<u_k<w_i$, taken in positional order. Each such $k$ is unused at that coordinate when reached, so its value is still the one at the start of the coordinate. This includes all upward transpositions, with no restriction on length increase. Any sequence constructed by this rule that reaches $w_t$ lies in $[x_t,w_t]$ by transitivity.

## Coordinates before the suffix for $t\ge1$

Use $h=2t-2, r=3t-2, M=3t+1$.

- For $i=0,\ldots,t-2$ the current value is $t+3-i$ and the target $t+8+i$ is at $r-i$. Earlier swaps used partners strictly to the right of $r-i$. Intervening entries from the first block and the singleton $2$ are below the current value. Entries from the ascending high block and the part of the descending high block to the left of $r-i$ are above the target. Hence only $(i,r-i)$ can occur at $i$. These swaps replace the descending high block in positions $2t,\ldots,r$ by $5,\ldots,t+3$ in increasing order.
- For $i=t-1,\ldots,h-1$ the current value is $4$ and its target is at $i+1$. Initially the latter is the first entry of $[2t+7\uparrow3t+5]$, and each forced swap marches $4$ one position to the right. There is no optional partner before the adjacent target. These two steps contribute $2t-2$ edges.
- At $i=h$, the current value is $4$, the target $3t+6$ occurs at $M$, and the entries between $h$ and $M$ are $2,[5\uparrow t+3],1,0$. Exactly the positions $2t,\ldots,r$ are eligible optional partners. Their values increase with position, so any subset is allowed. The target at $M$ rules out any partner beyond $M$.
- Let $j_1<\cdots<j_k$ be the selected partners and put $j_0=2t-1, j_{k+1}=M$. Before these $h$-swaps the middle block targets through $r$ are $w_j=j-2t+5$ for $2t-1\le j\le r$. In particular $w_{j_0}=4$. After the $h$-swaps, all the middle coordinates through $r$ outside $j_0,\ldots,j_k$ already agree with their targets, and each target $w_{j_s}$ is at $j_{s+1}$ for $0\le s\le k$. The current value at $j_0$ is $2$. The unique way to finalize the $j_s$ is to swap $(j_s,j_{s+1})$ in this order, moving $2$ along the list. All intervening middle-block entries are finalized and exceed $w_{j_s}$. At the last step, the two intervening suffix entries $1,0$ are below $2$. Thus the only partner permitted at each $j_s$ is its target position. In particular there are no further cross edges. The steps starting at $h$ and ending with $2$ at $M$ contribute $2(k+1)$ edges. This also works when $t=1$ and the optional set is empty.

## The suffix

All positions before $M-2$ are now fixed. Subsequent edges have both ends at or beyond $M-2$. This suffix, standardized to the integers $0,\ldots,7$, has current word $10265437$ and target $45670123$. At coordinates $0,1,2$ the mandatory partners are respectively $5,4,3$. At $0$ only partner $2$ is optional. At $1$, regardless of the first choice, only partner $2$ is optional. At $2$ there is no space for another partner. Directly applying those swaps gives the following states at coordinates $3,4,5,6,7$.

| Use $(0,2)$ | Use $(1,2)$ | State at $3,4,5,6,7$ | Partners at $3$ | Total suffix edges |
|---|---|---|---|---:|
| no | no | $2,0,1,3,7$ | $6,7$ | 5 |
| no | yes | $0,2,1,3,7$ | $4,6,7$ | 7 |
| yes | no | $1,0,2,3,7$ | $5,6,7$ | 7 |
| yes | yes | $0,1,2,3,7$ | $4,5,6,7$ | 9 |

To see uniqueness in this table, the remaining tail at $4,\ldots,7$ must already be increasing after coordinate $3$. Later upward swaps would increase the inversion count within that tail and cannot reach its increasing target. At coordinate $3$, the partner $7$ is mandatory. When the state at $6$ is $3$, that coordinate must become $2$, so it is selected, preceded by the partner holding $2$ unless the active value is already $2$. In the second row this forces $4$, and optional $5$ is ruled out because selecting it before $4$ violates positional order and selecting it after $4$ would decrease the active value. In the third row this forces $5$, and position $4$ is already final and holds $0$. In the first row the active value is $2$ and $4,5$ are already final. In the fourth row positions $4,5,6$ each differ from their final values and must all be selected. In every row the indicated partners give the required tail.

For $t=0$, the coordinate rule applied to $2106435\to6234501$ forces $(0,3),(1,3)$, giving $6201435$. At $2$ the target partner is $5$ and only $3$ is optional (the value at $4$ is too large). Without that option the word becomes $6231405$, then the forced $(3,4)$ gives $6234105$ and the only edge at $4$ is $(4,6)$. With the option the word becomes $6230415$, then the forced $(3,4)$ gives $6234015$. At $4$, partner $6$ is mandatory and the optional $5$ is necessary to leave the increasing tail $0,1$. The two paths therefore have five and seven edges, as required.

Combining the bulk and suffix contributions for $t\ge1$ gives
$$
  z^{2t-2}\sum_{k=0}^{t-1}\binom{t-1}{k}z^{2(k+1)}\cdot z^5(1+z^2)^2
  =z^{2t+5}(1+z^2)^{t+1}.
$$


## Review

A second independent referee pass found this argument sound: all four earlier gaps are closed. Separately written code enumerated every increasing Bruhat-graph path for $t\le8$ and confirmed each forced edge, each excluded edge and the four-row suffix table, with zero failures.
