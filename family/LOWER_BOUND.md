# Attempts at a growing lower bound

The block family satisfies $\mu\ge1+3t$ at every computed level. The proof below simplifies its KL recurrence uniformly. A transfer between consecutive levels remains open.

## Removing a uniform set of descents — PROVED

Let $h=2t-2$ and $M=3t+1$ as in [FAMILY.md](FAMILY.md). Starting at $t\ge1$, multiply both endpoints on the left by the simple reflections $s_{t+7},s_{t+8},\ldots,s_{3t+5}$ in that order. Here $s_j$ swaps values $j,j+1$. At step $j$, the value $j$ is at position $M+5$ in the lower word and $M+1$ in the upper word. All entries at least $j+1$ are in the prefix of length $M+1$ in both words. Swapping $j,j+1$ in the upper word loses one in this prefix count, so the old lower word is not below the new upper word. At this common left descent, the KL recurrence has only the term with both endpoints multiplied by $s_j$. The full polynomial and gap are preserved.

Write $(a,b)$ for the new pair. Its upper word is $[t+7\uparrow3t+5][4\uparrow t+6](3t+6,0,1,2,3)$. For $t\ge2$, use the right simple reflection $s=s_h$ and $v=bs$. Then $\mu(a,b)=\mu(as,v)$:

1. At the common descent $s$, the positive contributions to $\mu(a,b)$ in the recurrence are $\mu(as,v)$ and $[q^{(d-3)/2}]P_{a,v}$. The second is zero. The upper endpoint $v$ has descents at both $h-1$ and $h+1$, where $a$ has ascents. Lift the lower endpoint by these commuting reflections. The polynomial is preserved and the gap drops from $d-1$ to $d-3$, taking the degree bound strictly below $(d-3)/2$.
2. A correction indexed by $a\le z<v$ with $zs<z$ can contribute at the degree bound only as $\mu(a,z)\mu(z,v)$, with both gaps odd and positive. If $v$ does not cover $z$, nonzero $\mu(z,v)$ forces both descents at $h-1,h+1$ to belong to $z$. Lower-end lifting then places $a s_{h-1}s_{h+1}\le z$, so the gap from $a$ to $z$ is at least two. Already the ascent of $a$ at $h-1$ forces $\mu(a,z)=0$ by lower-end lifting and the degree bound.
3. No lower cover $z$ of $v$ has $zs<z$. The values at positions $h,h+1$ in $v$ are $4,n-2$. Increasing $4$ by a downward transposition requires swapping with a value to its left, all of which are below $n-2$. Lowering $n-2$ enough requires a swap with a later $0,1,2,3$, and the intervening $5$ blocks a cover. The direct swap of $h,h+1$ is upward.

**COMPUTED.** [recurrence_probe.py](recurrence_probe.py) computes both positive contributions and the total correction for first levels. At the displayed right descent for $t=2,3$, the even-gap term and total correction both vanish. [reduce_mu.py](reduce_mu.py) checks the same criteria at further levels. The gap of the resulting pair remains $7+4t$, so this reduction does not identify $\mu$ at different levels.

## Other proposed approaches

The upper word contains 3412 by taking two entries in the middle block and two in the last block, and 321 by taking one entry from each block. The covexillary and 321-hexagon-avoiding formulas thus do not apply directly. [Billey–Warrington](https://arxiv.org/abs/math/0005052).

For the $q$-derived polynomial $D=(q^dP(q^{-1})-P(q))/(q-1)$, with $k=(d-1)/2$, $\mu=[q^k]D-[q^{k-1}]D$ by the degree bound. The positive parabolic and hypercube decompositions of $D$ bound its individual coefficients. The desired lower bound would require control of the difference of adjacent coefficients. KL inversion includes the $R$-polynomials and KL polynomials at other interval elements. A concrete obstruction comes from the direct product of $t+1$ longest-element intervals of $S_3$ with $t+4$ rank-one intervals. Its normalized $R$-polynomial is also $z^{2t+5}(1+z^2)^{t+1}$ and its gap is $4t+7$, while its KL polynomial is $1$ by multiplicativity and smoothness of each full flag variety. Thus the endpoint $R$-polynomial and gap alone cannot imply even $\mu>0$ for arbitrary intervals. Using the genus-zero hypotheses would need additional information about the other subintervals. [Gurevich–Wang](https://arxiv.org/abs/2303.09251). [Blundell et al.](https://arxiv.org/abs/2111.15161).

## Comparison with known exponential coefficients

**PROVED.** Goertzen, Lacabanne, Tubbenhauer and Vaz give $\mu=2^{m/2}$ for even levels of a three-row tableau family. Their displayed pairs for every even $m\ge2$ fail the genus-zero equation, including after compression. [Webs and exponentially large mu-coefficients, Theorem 1B.1 and Definition 2C.6](https://arxiv.org/html/2610.34982v2).

Their endpoints $x,y$ have gap $17m+11$ in $S_{9m+12}$. Conjugate $x^{-1}y$ by $x$ to obtain $yx^{-1}$. Its inverse sends the zero-based position of the $k$-th occurrence of letter $L$ in the upper word to $3k+L$, with occurrence indices starting at zero and $A,B,C$ numbered $0,1,2$. This follows from the repeated $ABC$ lower word. Reversing this map using the three blocks in their Definition 2C.6 gives the following disjoint cycles of $yx^{-1}$:

- For $0\le i<m$, the four-cycle $(9i+8,9i+13,9i+15,9i+10)$ and the fixed point $9i+16$.
- Four additional fixed points $0,1,7,9m+11$.
- One remaining cycle obtained by concatenating $2,5$, each $(9i+11,9i+14)$ in increasing $i$, then $9m+8,9m+10,9m+9$, each $(9i+12,9i+9)$ in decreasing $i$, then $4,6,3$.

Thus $c=2m+5$ and $d-n-c+2=6m-4>0$. Each common-point cancellation preserves $d$ and drops $n,c$ by one, increasing this numerator by two. It cannot reach zero. This calculation uses the numerator of the connected-case formula as a necessary condition, since the original chain graph can have isolated positions.

**COMPUTED.** [web_genus.py](web_genus.py) verifies these cycles and screens all simultaneous promotions of those tableaux for $m=2,4,\ldots,12$. After compression their smallest connected-case numerator was $6m$ at each tested level. This gives no conclusion about other transformations of the published family or all levels of the promotion orbit. [Promotion invariance, Lemma 3A.1](https://arxiv.org/html/2610.34982v2).
