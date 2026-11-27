# An exact formula for the coefficient of $q$

**PROVED.** For the block family in [FAMILY.md](FAMILY.md) and all $t\ge1$,
$$
[q]P_{x_t,w_t}(q)=\frac{3t^2+9t+12}{2}.
$$
At $t=0$ the value is $4$. This establishes quadratic growth in the linear coefficient. The coefficient $\mu$ is at degree $3+2t$ and requires a different argument.

## Extracting the coefficient

In KL inversion,
$$
q^dP_{x,w}(q^{-1})=\sum_{x\le z\le w}R_{x,z}(q)P_{z,w}(q),
$$
compare degree $d-1$. The top term $z=w$ contributes $-d+(t+1)$, since the normalized $R$-polynomial is $z^d+(t+1)z^{d-2}+\cdots$. In the change back to $R(q)$, those terms give $(q-1)^d+(t+1)q(q-1)^{d-2}$ and the rest have degree at most $d-2$. Each coatom contributes one by monicity and $P_{z,w}=1$. The degree bound makes every other summand lower degree. Consequently $[q]P_{x,w}$ equals the number of coatoms plus $t+1-d$.

## Counting the coatoms — PROVED

Write $A=2t-1,\ B=t+4,\ H=t+8,\ M=3t+1$. The upper word has three increasing blocks of sizes $A,B,4$, with values decreasing from one block to the next. A downward transposition is a cover precisely when it crosses between consecutive blocks. Swaps within a block are upward and swaps between the first and third blocks have an intervening value of the middle block strictly between their endpoints.

For a downward cover swapping positions $i<j$ with values $a>b$, the resulting element lies above $x_t$ exactly when the prefix slack is positive at every prefix length $i+1\le p\le j$ and threshold $b+1\le q\le a$. The slack is the number of entries at least $q$ in the upper prefix minus that count in the lower prefix. Equivalently it is the lower count of entries below $q$ minus the upper count below $q$.

### First and middle blocks

Write $i=u,\ j=A+v$, with $0\le u<A,\ 0\le v<B$. The condition is
$$
v\le t+2,\qquad u+v\ge t-1.
$$

For $p\le A$ and $q\ge H$, the high entries in the lower prefix are a subset of those in the upper prefix and omit its maximum $H+p-1$. The maximum is at least $q$, since $p\ge u+1$ and $q\le H+u$. The slack is therefore positive. For $q<H$ the upper prefix contains only entries at least $q$. The lower prefix has an entry below $q$ for all these rows and thresholds exactly when it has one at $p=u+1,\ q=5+v$. For $u<t$ its smallest entry there is $t+3-u$, giving the condition $u+v\ge t-1$. For $u\ge t$ the entry $4$ already suffices, and the condition is automatic.

For $A<p\le A+v$, all middle-block entries in the upper prefix lie below $5+v$. If $v\le t+2$, then $p\le M$ and the lower prefix omits the high value $n-1$, so the slack for $q\ge H$ is positive. For $5+v\le q<H$, the upper count is $A$. The lower count is at most
$$
(t-1)+\min(t-1,v-1)+\max(0,t-1-v)\le 2t-2,
$$
from the $t-1$ ascending high entries, at most $v-1$ descending high entries, and the eligible entries of the first low block. The case $v=0$ has no rows with $p>A$. If $v=t+3$, the row $p=M+1$ has all high entries in both prefixes, giving zero slack at $q=H$ and excluding the swap.

This contributes $A(t+3)-t(t-1)/2$ coatoms.

### Middle and last blocks

Write $i=A+v,\ j=M+2+u$, with $0\le v<B,\ 0\le u<4$. The condition is $u\ge2$ for $v<t$, $u\ge1$ for $v=t$, and there is no restriction for $v>t$.

At thresholds $u+1\le q\le 4+v$, the number of entries below $q$ in the upper prefix is $\max(0,q-4)$ throughout $A+v+1\le p\le M+2$. Thus only the first row of this range matters. If $v<t$, the lower prefix there has $2$ as its only entry below 4, and already has every $4,\ldots,q-1$ when $q\ge4$. Positive slack for every threshold is equivalent to $u\ge2$. If $v=t$, the low entries are $1,2$ and the same argument gives $u\ge1$. For $v=t+1,t+2,t+3$, the lower prefix includes $0,1,2$ and lacks at most two of $4,\ldots,q-1$, so has positive slack at all required thresholds.

The later rows are $p=M+2+\ell$, where $1\le\ell\le u$. The upper count below $q$ gains exactly $\ell$, since the new upper values are $0,\ldots,\ell-1$. If $q\le3$, the lower count below $q$ is $q>\ell$. If $q\ge4$, the lower prefix includes $0,1,2$, includes $3$ when $\ell=3$, and lacks at most $\max(2-\ell,0)$ values among $4,\ldots,q-1$. The slack is at least $3+[\ell=3]-\ell-\max(2-\ell,0)>0$. These later rows impose no further restrictions.

This contributes $2t+15$ coatoms. Adding both classes gives $(3t^2+15t+24)/2$, and substitution in the inversion formula proves the claim.

**COMPUTED.** [coatoms.py](coatoms.py) checks the precise transposition classification by direct Bruhat tests for $1\le t\le20$, and counts 10 coatoms at the base level. The latter gives $10+1-7=4$. [Exact output](coatoms.out).
