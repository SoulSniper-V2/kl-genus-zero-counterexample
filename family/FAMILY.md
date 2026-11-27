# NEW CONSTRUCTION — connected genus-zero Bruhat intervals

**PROVED.** Explicit pairs $(x_t,w_t)$ satisfy all the structural hypotheses of PatternMiner’s `conj:kl-genus-zero` for every integer $t\ge0$. They reproduce the three earlier pairs and simultaneously contain the preceding level as permutation patterns. The normalized $R$-polynomial is $z^{2t+5}(1+z^2)^{t+1}$ for $t\le10$. The written argument for all $t$ is a sketch. An independent referee found gaps: it does not handle non-cover Bruhat edges, and the forcing steps and the suffix factorization are not proved.

**COMPUTED.** The Kazhdan–Lusztig coefficients at the degree bound for levels $0,\ldots,5$ are $1,4,7,10,14,19$. Warrington’s original C engine independently reproduced the full $S_{16}$ polynomial.

**CONJECTURED.** The sequence satisfies $\mu(x_t,w_t)\ge1+3t$. Equality first fails at $t=4$. An unbounded lower bound for the genus-zero class remains unproved.

See [STATEMENT.md](STATEMENT.md) and the [main README](../README.md). [PatternMiner, arXiv:2611.33966v1](https://arxiv.org/abs/2611.33966).

## Block formula — PROVED

Use zero-based entries and positions. Write $[a\uparrow b]$ and $[a\downarrow b]$ for inclusive ascending and descending lists. A list in the wrong direction is empty. Take $x_0=2106435,\ w_0=6234501$. For $t\ge1$ use the concatenations
$$
\begin{aligned}
x_t&=[t+3\downarrow4]\,[2t+7\uparrow3t+5]\,(2)\,
     [2t+6\downarrow t+8]\,(1,0,3t+6,t+6,t+5,t+4,3,t+7),\\
w_t&=[t+8\uparrow3t+6]\,[4\uparrow t+7]\,(0,1,2,3).
\end{aligned}
$$
The blocks partition $0,\ldots,3t+6$ in each word. For $t=1$ this gives a transformed version of the $S_{10}$ witness in the main README. The polynomial reported below is calculated directly on the transformed pair.

For $t\ge2$, delete positions $0,t,2t$ in both words and separately standardize their remaining values. In $x_t$ the deletions remove the first entry of each of its three variable blocks. In $w_t$ they remove two entries from its first block and one from its second block. The surviving blocks standardize to the preceding level. For $t=1$, delete $3,7,8$ to obtain the base. The deleted value sets generally differ and the length gap changes by four. This containment does not give an interval pattern isomorphism or identify the coefficients at the two different degree bounds.

## Bruhat covers and connectivity — PROVED

An upward swap $(i,j)$ of positions $i<j$ is a cover precisely when the endpoint values $a<b$ have no intervening value in $(a,b)$. Set $h=2t-2,\ r=3t-2,\ M=3t+1$.

1. Swap $(i,r-i)$ for $i=0,\ldots,t-2$. The swapped values are $t+3-i,t+8+i$. The intervening tail of the first block and the $2$ are below the smaller value. The second block and earlier entries of the descending high block are above the larger value. The high block becomes $5,\ldots,t+3$ in increasing order.
2. Swap $(i,i+1)$ for $i=t-1,\ldots,2t-3$, walking $4$ across the second block to $h$ by adjacent covers.
3. Swap $(h,j)$ for $j=2t,\ldots,r$. The endpoint values are consecutive, raising the value at $h$ from $4$ to $t+3$ and leaving $4,\ldots,t+2$ at those positions. Then swap $(h,M)$, raising $t+3$ to $3t+6$ over $2,[4\uparrow t+2],1,0$, all smaller than $t+3$.
4. Swap $(i,i+1)$ for $i=2t-1,\ldots,3t-3$, walking $2$ across $4,\ldots,t+2$ by adjacent covers. Swap $(r,M)$, exchanging $2,t+3$ over $1,0$.
5. The suffix at $M-2$ is now $(1,0,2,t+6,t+5,t+4,3,t+7)$. Make the swaps
   $$
   (M-2,M),(M-2,M+3),(M-1,M),(M-1,M+2),(M,M+1),
   (M+1,M+2),(M+1,M+3),(M+1,M+4),(M+1,M+5).
   $$
   The first four exchange $(1,2),(2,t+4),(0,1),(1,t+5)$. The first and third have consecutive values, and the second and fourth pass only smaller or larger values. The fifth is adjacent. The last four raise the value at $M+1$ along $0,1,2,3,t+7$, using consecutive values or passing only $0,1,2$ in the final swap.

At termination the first $2t-1$ entries are $[t+8\uparrow3t+6]$, the subsequent entries before $M-2$ are $[4\uparrow t+3]$, and the final suffix is $(t+4,t+5,t+6,t+7,0,1,2,3)$. The chain ends at $w_t$ and has $d=(t-1)+(t-1)+t+t+9=7+4t$ covers. Phase 2 joins $[t-1,h]$. Phase 3 joins $h$ to $M$ and every position in $[2t,r]$. Phase 1 attaches $[0,t-2]$ through $[2t,r]$. Phase 4 attaches $2t-1$ to $M$ through $r$, including when $r=2t-1$. Phase 5 attaches $M-2,M-1,M+1$ to $M$ and every remaining position to $M+1$. Thus the graph is connected.

For $t=0$, the successive swaps are $(0,3),(1,3),(2,3),(2,5),(3,4),(4,5),(4,6)$. The value pairs are $(2,6),(1,2),(0,1),(1,3),(0,4),(0,1),(1,5)$. The cover criterion holds in each case. These seven edges connect all positions and end at $w_0$.

## Cycles and genus — PROVED

For $t\ge1$, direct substitution into $i\mapsto x_t^{-1}(w_t(i))$ gives the cycles
$$
(i,r-i)\ (0\le i\le t-2),\quad (M-2,M+3),\quad (M-1,M+2),\quad
(t-1,t,\ldots,h,M,M+1,M+5,M+4,2t-1).
$$
For $t=0$ they are $(0,3,4,6,1),(2,5)$. Thus the cycle type is $(t+5,2^{t+1})$ and $c=t+2$. There is no position where $x_t$ and $w_t$ agree, so cancellation is impossible. The length gap is odd and
$$
2G=(7+4t)-(7+3t)-(t+2)+2=0.
$$

## Increasing paths and the $R$-polynomial — PROOF SKETCH (computer-checked for $t\le10$)

Use Dyer’s increasing-path formula with the lexicographic reflection order on position transpositions $(i,j)$. It is a reflection order since $(i,j)<(i,k)<(j,k)$ for $i<j<k$. An increasing path processes first coordinates $i$ in order. If the current value at $i$ agrees with $w_i$, there is no swap at this first coordinate. Otherwise the final swap at $i$ must use the current position of $w_i$. Before it, a path can use an increasing subsequence of the intervening values strictly between the current value and $w_i$. This follows from the strict increase in the value at $i$ during all upward swaps with first coordinate $i$.

For $t\ge1$, all $2t-2$ swaps in phases 1 and 2 are forced by this rule. At $i=h$, the values $5,\ldots,t+3$ afford an arbitrary subset of optional swaps before the mandatory swap with $M$. If $k$ positions are selected, the swaps at $h$ shift $4$ to the first selected position, each selected value to the next selected position, and the last selected value to $M$. With an empty selection, $4$ goes directly to $M$. In the next phase the unselected positions already have their final values. The $2$ at $2t-1$ must move through the selected positions and then to $M$. At each step any intervening value above $2$ exceeds the desired value, so each of these swaps is forced. These two phases contribute $2(k+1)$ swaps.

At that point the suffix normalizes to $(1,0,2,6,5,4,3,7)$ with target $(4,5,6,7,0,1,2,3)$. Its first three coordinates have mandatory swaps $(0,5),(1,4),(2,3)$. The first two can be preceded by $(0,2),(1,2)$, respectively. For each choice the remaining low suffix must already be sorted after coordinate $3$, since its first mismatch would otherwise hold a value above its target. The subsequence rule gives these continuations at coordinate $3$.

| Include $(0,2)$ | Include $(1,2)$ | Second coordinates at $i=3$ | Total suffix swaps |
|---|---|---|---:|
| no | no | $6,7$ | 5 |
| no | yes | $4,6,7$ | 7 |
| yes | no | $5,6,7$ | 7 |
| yes | yes | $4,5,6,7$ | 9 |

For $t=0$ the same rule gives two paths of lengths five and seven. They are $(0,3),(1,3),(2,5),(3,4),(4,6)$ and the saturated chain listed above. Combining the contributions at $t\ge1$ gives the asserted formula, also valid at $t=0$.
$$
z^{2t-2}\sum_{k=0}^{t-1}\binom{t-1}{k}z^{2k+2}\cdot z^5(1+z^2)^2
=z^{2t+5}(1+z^2)^{t+1}.
$$
The [path enumeration](dyer_paths.py) and [normalized recurrence](r_probe.py) independently agree through $t=10$.

## Top KL coefficients — COMPUTED

| $t$ | $n$ | $x_t$ | $w_t$ | $d$ | $\mu$ |
|---:|---:|---|---|---:|---:|
| 0 | 7 | 2106435 | 6234501 | 7 | 1 |
| 1 | 10 | 4210976538 | 9456780123 | 11 | 4 |
| 2 | 13 | 54b2a10c87639 | abc4567890123 | 15 | 7 |
| 3 | 16 | 654de2cb10f9873a | bcdef456789a0123 | 19 | 10 |
| 4 | 19 | 7654fgh2edc10ia983b | cdefghi456789ab0123 | 23 | 14 |
| 5 | 22 | 87654hijk2gfed10lba93c | defghijkl456789abc0123 | 27 | 19 |

The $t=3$ polynomial has coefficients $1,33,402,2366,7334,12081,10022,3656,477,10$ in ascending order. Three C++ configurations agree but share solver code. Warrington’s original C program independently confirmed the entire $t=3$ polynomial. The publish-folder recurrence was also attempted and stopped after several minutes without a result. [C++ full polynomials](full_polys_t0-3.txt). [Warrington’s result](warrington_klc_t3.out). [Rank-24 coefficients](mu_values.txt).

The construction was discovered by fixing the $S_{16}$ upper endpoint to the three increasing blocks and searching simultaneous three-position extensions of the $S_{13}$ witness. There were 90 insertion records and 36 distinct candidates. The witness with $\mu=10$ suggested the block lengths. [Search script](search.py).

## Reproduction

Run from this directory.

~~~sh
python3 family.py --detail 0 1 2 3 4 5
python3 -B verify_formulas.py
python3 -B dyer_paths.py 0 1 2 3 4 5 6 7 8 9 10
~~~

The generic structural checker finds a saturated chain by prefix tests and covers. For $n\le16$ the generator also runs the published hexadecimal checker. The second script checks the displayed chain, cycles, and pattern containment through $t=100$.

~~~sh
KLC=/path/to/klc-cpp   # separate C++ engine, not included in this repository
cmake -S "$KLC" -B build24 -DKLC_MAX_N=24 -DKLC_BUILD_TESTS=OFF -DKLC_CACHE_MIB=256 -DCMAKE_BUILD_TYPE=Release
cmake --build build24 --target klc_cpp -j1
clang++ -O3 -std=c++20 -DKLC_MAX_N=24 -DKLC_CACHE_MIB=256 -I "$KLC/include" mu24.cpp build24/libklc.a -o mu24
python3 family.py --pairs 0 1 2 3 4 5 | ./mu24
~~~

Warrington’s engine expects consecutive ASCII characters beginning with 0. [Original program](https://gswarrin.w3.uvm.edu/research/klc/klc.html).

~~~sh
python3 -B -c 'from family import endpoints; print(*("".join(chr(48+v) for v in p) for p in endpoints(3)))' > warrington_pairs16.tsv
/path/to/klc_warrington 16 warrington_pairs16.tsv
~~~

See [LOWER_BOUND.md](LOWER_BOUND.md) for the proved descent reduction and the comparison with known exponential coefficients.


## Provenance

This construction, its proofs and the computations above were produced by GPT-6.2 Sol (OpenAI) working as an agent in the same AI harness as the rest of this repository. The lead agent (Claude Opus 5.5) independently re-checked the structural hypotheses for $t\le5$ with a separate checker, and re-ran Warrington's klc program on $t=0,1,2,3$ ($\mu=1,4,7,10$). No human expert has reviewed the proofs.
