# Lean proof: the family satisfies every hypothesis, for all t

This is Lean 4 v4.36.0 with Mathlib (pinned in `lake-manifest.json`).
For every `t : Nat`, `KLGenusZeroFamily.family_hypotheses_all` in
`KLGenusZeroFamily/ChainAssembly.lean` proves that the pair `(xFun t, wFun t)`
in S_{3t+7} has the following properties:

- both endpoints are permutations, and `x ≤ w` in Bruhat order (the rank-matrix criterion);
- the length difference is `d = 7 + 4t`, which is odd;
- the relative permutation has `c = t + 2` cycles;
- the pair is uncompressible in Warrington's sense;
- the displayed list of transpositions is a saturated chain from `x` to `w`;
- the transposition graph of that chain is connected;
- the genus `G = (d - n - c + 2)/2` is 0.

The definitions are in `KLGenusZeroFamily/Basic.lean`. The endpoints agree with
`family/family.py`, and `FiniteChecks.lean` re-checks the full conjunction by
`decide` for `t = 0..5`.

The value of mu is **not** proved here. The mu values in the main README are computed.

## Build

```sh
lake exe cache get   # downloads Mathlib build files
lake build
lake env lean AxiomAudit.lean
```

The expected axiom output is:

```text
'KLGenusZeroFamily.family_hypotheses_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The project uses no `sorry`, `admit`, `native_decide`, custom `axiom`, `implemented_by` or `unsafe`.
A fresh build against the pinned Mathlib takes about 3 minutes once the Mathlib cache is present.
