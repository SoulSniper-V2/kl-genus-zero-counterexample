# A counterexample to PatternMiner's `conj:kl-genus-zero`

The appendix of *PatternMiner: Automated Mathematical Discovery Through LLM-Guided Training and Interpretation of Small Models* (Zeng, Hasan, Yang, Meng, Kvinge; [arXiv:2611.33966v1](https://arxiv.org/abs/2611.33966)) states:

> **Conjecture (conj:kl-genus-zero).** For every uncompressible type-A interval $[x,w]$ with connected transposition graph and odd length $d$, if $G(x,w)=0$, then $[q^{(d-1)/2}]P_{x,w}(q)\le 1$.

Here $G(x,w)=(d-m-c+2)/2$, where $m$ is the number of positions and $c$ is the number of cycles of $x^{-1}w$, fixed points included.

**The conjecture is false.** Each pair below satisfies every hypothesis, yet its top Kazhdan–Lusztig coefficient is larger than 1. Permutations are in zero-based one-line notation, with `a`=10, `b`=11 and `c`=12.

| | $x$ | $w$ | $d$ | $c$ | $G$ | $P_{x,w}(q)$ | $\mu=[q^{(d-1)/2}]P$ |
|---|---|---|---|---|---|---|---|
| $S_{10}$ | `0543219876` | `5789023461` | 11 | 3 | 0 | $1+11q+38q^2+56q^3+33q^4+4q^5$ | **4** |
| $S_{12}$ | `10765432ba98` | `479ab0135682` | 13 | 3 | 0 | $1+15q+70q^2+143q^3+134q^4+50q^5+4q^6$ | **4** |
| $S_{13}$ | `54b2a10c87639` | `abc4567890123` | 15 | 4 | 0 | $1+21q+159q^2+549q^3+901q^4+646q^5+148q^6+7q^7$ | **7** |

- **$S_{10}$ is the smallest possible rank.** McLarnan and Warrington showed that every $\mu$ in $S_n$ for $n\le 9$ is 0 or 1.
- **The $S_{12}$ pair is in the class $(m,d,c)=(12,13,3)$** that the paper's Theorem `thm:kl-twelve` singles out, the one this conjecture was meant to exclude.
- **What this does not affect:** combinatorial invariance, and the paper's other conjecture, `conj:kl-descent`.

## Check it

```sh
sh run_all.sh
```

This runs two programs:
1. **`check_structure.py`** (Python 3, standard library only) recomputes every hypothesis from scratch for all three pairs: Bruhat order, odd length, uncompressibility (Warrington's $D_{x,w}$ cancellation test, as defined in the paper's appendix), a saturated chain and its transposition graph, and $G$.
2. **`klrec.cpp`** (C++17) computes $P_{x,w}$ exactly, with the standard simple-reflection recurrence in exact integer arithmetic. It takes about 0.3 s for $S_{10}$ and about 30 s for $S_{12}$. The $S_{13}$ pair takes much longer; run `./klrec 54b2a10c87639 abc4567890123` to check it.

**Other independent computations:**
- The $S_{12}$ polynomial was also computed with du Cloux's Coxeter3 ([tscrim/coxeter](https://github.com/tscrim/coxeter)) and with a third engine.
- The $S_{10}$ polynomial was computed by two separately written engines: `klrec` here, and the search engine that found the pair.
- The $S_{13}$ value was computed by three variants of one engine, which was validated on Warrington's published $S_{13}$ value $\mu=796$. It has not yet been confirmed by Coxeter3.

**Lean.** `lean/` (Lean 4 v4.36.0, core only, no Mathlib) proves that the $S_{12}$ pair satisfies every hypothesis of the conjecture: it is a permutation pair, $x\le w$ in Bruhat order, $d=13$, $c=3$, it is uncompressible, it has an explicit saturated chain with a connected transposition graph, and $G=0$. The proofs use `decide` only. `#print axioms` reports no axioms at all. The value of $\mu$ is **not** proved in Lean. The interval has 38,080 elements, too many for kernel reduction.


## An infinite family, and growing mu

[family/](family/FAMILY.md) gives explicit pairs $(x_t,w_t)$ in $S_{3t+7}$, for every $t\ge0$, that satisfy every hypothesis of the conjecture: uncompressible, connected transposition graph, $d=7+4t$, $c=t+2$, $G=0$. The write-up proves these facts, and [lean-family/](lean-family/README.md) proves them in Lean for every $t$ (theorem `family_hypotheses_all`, Lean 4 v4.36.0 + Mathlib, no `sorry` or `native_decide`; `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`). As in the $S_{12}$ file, the value of $\mu$ is not part of the Lean proof. An independent re-implementation also checked them for $t\le40$. `python3 family/verify_formulas.py` checks the chains and cycles for $t\le100$. The normalized R-polynomial is $z^{2t+5}(1+z^2)^{t+1}$ for every $t$. The proof is in [family/R_PROOF.md](family/R_PROOF.md). An independent referee found it sound, and two separate methods confirm the formula for $t\le10$.

| t | n | x | w | d | mu |
|---:|---:|---|---|---:|---:|
| 0 | 7 | 2106435 | 6234501 | 7 | 1 |
| 1 | 10 | 4210976538 | 9456780123 | 11 | 4 |
| 2 | 13 | 54b2a10c87639 | abc4567890123 | 15 | 7 |
| 3 | 16 | 654de2cb10f9873a | bcdef456789a0123 | 19 | 10 |
| 4 | 19 | 7654fgh2edc10ia983b | cdefghi456789ab0123 | 23 | 14 |
| 5 | 22 | 87654hijk2gfed10lba93c | defghijkl456789abc0123 | 27 | 19 |
| 6 | 25 | 987654jklmn2ihgfe10ocba3d | efghijklmno456789abcd0123 | 31 | 25 |
| 7 | 28 | a987654lmnopq2kjihgf10rdcb3e | fghijklmnopqr456789abcde0123 | 35 | 32 |
| 8 | 31 | ba987654nopqrst2mlkjihg10uedc3f | ghijklmnopqrstu456789abcdef0123 | 39 | 40 |

The values for $t\le4$ were computed with Warrington's klc program and a separate C++ engine (klc-cpp), which agree on the full polynomials (for $t=4$: $1,48,845,7383,35719,99806,161455,146464,69375,15319,1245,14$). The values for $t=5,\dots,8$ come only from variants of klc-cpp, and $t=6,7,8$ were also computed on symmetric orientations of the pairs ($t=8$ with a coefficient-only variant of the engine, on two different orientations). For $2\le t\le8$ the data fit $\mu=4+\binom{t+1}{2}$. That would be quadratic growth, against linear growth for the Goertzen–Lacabanne–Tubbenhauer–Vaz family (see Credit). This is a conjecture and is not proved.

## Credit

- **The $S_{12}$ pair is not a new interval.** It is a subinterval of Warrington's published $\mu=26$ example, $10765432ba98\le 789ab1234560$ ([arXiv:1010.3961](https://arxiv.org/abs/1010.3961)), and values $\mu=4$ in $S_{10}$ go back to McLarnan–Warrington. What is new here is only that these explicit intervals lie in the conjecture's genus-zero class.
- **Prior genus-zero examples (found after our first commit).** Goertzen, Lacabanne, Tubbenhauer and Vaz give a linear family with $\mu=m+1$ in $S_{3m+3}$ ([arXiv:2610.34982](https://arxiv.org/abs/2610.34982), Remark 9A.1, and `linear_mu_and_webs_summary.pdf`, dated 6 November 2026, in [github.com/dtubbenhauer/mu](https://github.com/dtubbenhauer/mu)). Both predate PatternMiner. Its members are also genus zero in PatternMiner's sense. We checked their first two pairs: zero-based $x=210876543ba9$, $y=821b67450a93$ in $S_{12}$ ($d=13$, $c=3$, uncompressible, connected, $G=0$, $\mu=4$ by Warrington's klc) and the $S_{15}$ pair ($G=0$, $\mu=5$). So that family already contradicts the conjecture. Our block family is a different family: its ranks are $3t+7$ and theirs are $3m+3$. Its computed $\mu$ values grow faster (19 in $S_{22}$, against 7 for theirs in $S_{21}$), but its growth is not proved. Their supplement states a proof of the full polynomial, while their repository README notes that the argument is AI-generated and not yet checked by the authors; we confirmed their formula $[3]_q[m]_q(1+q)^m-q^{2m}-q^{2m+1}$ for $3\le m\le9$ with two engines. The genus-zero property of their family is our computation; their paper does not discuss genus.
- **Software:** Coxeter3 is by Fokko du Cloux.

## How this was produced

Arush Wadhawan directed AI agents: Claude Opus 5.5 together with AI coding agents, and GPT-6.2 Astra (OpenAI), which built the infinite family in family/. They searched for the pairs, wrote the checking code and the Lean file, and recomputed each hypothesis independently. No human expert has reviewed this yet. Corrections are welcome.
