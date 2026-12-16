# OrderedSubdivision

Barycentric subdivision on **ordered tuples with integer coefficients**, from the boundary identity to a uniform bound on the mesh of iterated subdivisions.

In `OrderedSubdivision.Ordered`, `Chain X n` is the free abelian group on maps `Fin n → X`. The index counts vertices. A tuple with n + 1 vertices represents dimension n, and the empty tuple gives the augmentation term. There is no quotient by orientations or degeneracies.

## Two levels of generality

1. For any type X, choose a vertex for every nonempty tuple. [Chains](OrderedSubdivision/Chains.lean) defines the boundary and subdivision using cones and proves that they commute. [Faces](OrderedSubdivision/Faces.lean) gives the alternating face formula. [Homotopy](OrderedSubdivision/Homotopy.lean) constructs H with ∂H + H∂ = id − sd on chains with at least one vertex per tuple. [Support](OrderedSubdivision/Support.lean) shows that subdivision and H preserve a vertex set P when every tuple in P has its chosen center in P. For an arbitrary choice of centers this additional conclusion need not hold.
2. For a real normed vector space, use arithmetic means. [Mesh](OrderedSubdivision/Mesh.lean) estimates the distance between nested face centers. The [main file](OrderedSubdivision.lean) proves that if every tuple in the support has diameter at most D ≥ 0, then after k subdivisions the same statement holds with bound **(n / (n + 1))ᵏ D**. In particular `eventually_small` gives a common threshold for all later iterations and all pairs of vertices within each surviving tuple, for any positive tolerance.

The bound concerns each tuple separately. Points in different tuples may be far apart. The chain identities are internal to this ordered model. There is no comparison theorem here with singular homology.

## Example

```lean
import OrderedSubdivision

open OrderedSubdivision

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {D : ℝ} (hd : 0 ≤ D) {c : Ordered.Chain E (n+1)}
    (hc : c ∈ bounded (n+1) D) :
    (Ordered.subdivide average (n+1))^[2] c ∈
      bounded (n+1) (((n : ℝ)/(n+1))^2 * D) :=
  iterated_diameter n 2 hd hc
```

## Related work

The contraction factor and chain homotopy are classical. See [Hatcher, *Algebraic Topology*, §2.1, proof of Proposition 2.21](https://math.uchicago.edu/~farb/algtop2023/Hatcher.pdf#page=65). Related Lean work includes the [integral tuple mesh lemma](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicTopology/IntegralHomology/Subdivision.lean#L62) and [one-step support bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Geometry/SingularHomology/SubdivisionSupportMesh.lean#L73) in openai/math. This library combines arbitrary choices of centers for the algebraic identities with an iterated, whole-chain support statement for arithmetic means.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit script and README with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 9 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation and a partial definition without the source guard.

## Author, license and citation

This library was extracted from earlier Lean proofs and adapted for independent use with Mathlib. The novelty of this formalization has not yet been established.

OpenAI Codex assisted with proof engineering, extraction, documentation and verification. Earlier project records also indicate assistance from Astra. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **OrderedSubdivision**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
