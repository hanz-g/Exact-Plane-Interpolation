# Exact Plane Interpolation I–II

[All results](../../README.md) · [Paper I](Statements.md#paper-i) · [Paper II](Statements.md#paper-ii) · [Supplementary results](Statements.md#supplementary-results)

The [joint theorem](Lean/EPI/I_II/Explicit.lean) brings together six statements from Papers I and II. The [manuscript index](Statements.md) also covers results outside this conjunction.

## Using the theorem

```lean
import EPI.I_II.Explicit

set_option maxRecDepth 65536 in
example : ∃ P, EPI.I_II.Explicit.Minimum.Minimal P :=
  EPI.I_II.simultaneous_explicit.2.1
```

The theorem `EPI.I_II.simultaneous_explicit` is a right-associated conjunction. The table uses `h` for that theorem. The source links lead to the six statements before expansion.

| Projection | Content | Source |
| --- | --- | --- |
| `h.1` | I, Theorems A and B for a single tuple satisfying simultaneous minimality | [partI_minimum](Lean/EPIPartI.lean) |
| `h.2.1` | Existence of such a tuple | [partI_exists](Lean/EPIPartI.lean) |
| `h.2.2.1` | I, Proposition 2.1 and the two-contact estimates of Section 3 on one marked surface | [partI_pair](Lean/EPIPair.lean) |
| `h.2.2.2.1` | II, Theorem A in terms of sections, prescribed vanishing and critical jets | [partII_gluing](Lean/EPIIdeal.lean) |
| `h.2.2.2.2.1` | II, Theorem B, including inverse formulas and the two thresholds on compact sets | [theoremB093](Lean/EPIPaperIITransportDiffeomorphism.lean) |
| `h.2.2.2.2.2` | II, Theorem 3.1, including the two maxima, minimum and bounds on an ordered open set | [partII_simultaneous](Lean/EPISeam.lean) |

[The expansion procedure](Lean/EPI/I_II/Expand.lean) specializes the source universe parameters to zero. The statement uses only constants from Lean and Mathlib. Its proof uses this project and TauCeti. The source declarations remain available at their original universes.

## Interpretation

**Paper I.** The first conjunct applies to every ordered tuple of ten distinct complex projective points satisfying simultaneous minimality. This means that for **every** nonnegative degree and vector of nonnegative multiplicities, the dimension of the space of forms at that tuple is minimal among all ordered tuples of ten distinct points. The second conjunct proves that such a tuple exists. The comparison uses intersections of ordinary powers of the homogeneous point ideals. Both zero multiplicities and comparison points on the line at infinity are allowed.

For an affine tuple, [`veryGeneral_iff_minimal`](Lean/EPIPaperIVeryGeneral.lean) identifies the original `EPI.Ten.VeryGeneral` condition with simultaneous minimality of its projective image. For a projective tuple, [`minimal_iff_chart`](Lean/EPIPaperIVeryGeneral.lean) gives the equivalence in any chart of the stated form containing all ten points. See the [change of chart](Lean/EPIPaperIVeryGeneralCharts.lean).

The construction and degeneration estimates in the third conjunct share the same marked data. For [I.2.6](Statements.md#i26), distinguish the hypotheses on a given family from the construction of a full slice with four marks fixed. The [fixed-frame argument](Lean/FixedFrameBridge.lean) starts with marked charts and ambient equations. See also [the tangent calculation](Lean/FrameTangents.lean) and [the logarithmic tangent condition](Lean/FamilyLog.lean).

**Paper II.** The fourth conjunct expresses vanishing on the surface using powers of point ideals. The [blowup formulation](Lean/BiranIIActualOriginalTheoremASameBaseDenseOpen.lean) is also available. The last conjunct includes a finite-dimensionality hypothesis on the original space of sections. For the construction and identification of the geometric restriction maps, see [the simultaneous gluing theorem](Lean/BiranIIJointSimultaneousGluing.lean).

## Building and checking

The [toolchain](../../lean-toolchain) selects Lean 4.37.0-rc2. The [manifest](../../lake-manifest.json) pins Mathlib, TauCeti and their dependencies. Run all commands from the [repository root](../../README.md). The numerical certificates are included as Lean source files. Lean checks them during the build without a separate generator.

The first build can take substantial time and memory. To reduce concurrency, set `LEAN_NUM_THREADS` to a small positive integer before building.

To build the joint theorem and inspect its constants, axioms and first hypothesis, run

```sh
lake build EPI.I_II.Explicit
lake env lean -s65536 results/epi-i-ii/checks/Explicit.lean
```

For the [manuscript supplements](Lean/EPI/I_II/Manuscript.lean) and public declaration list, run

```sh
lake build EPI.I_II.Manuscript
lake env lean -s65536 results/epi-i-ii/checks/Public.lean
```

The [public check](checks/Public.lean) verifies that the [I–II list](checks/public-names.txt) contains 16,927 distinct declarations and that each depends only on the allowed axioms `propext`, `Quot.sound` and `Classical.choice`.

### Reference check

The [reference check](checks/Reference.lean) reconstructs the six statements without importing the joint theorem. It checks the fixed expression graph node by node using the same expansion procedure as the solution. Run this check in the same checkout used for the preceding commands.

```sh
lake build EPI.I_II.Explicit Comparator.I_II.SpecData
lake env lean -s65536 results/epi-i-ii/checks/Reference.lean
```

This checks agreement with the six Lean statements. Assessing correspondence with the papers also requires reading their hypotheses and conclusions.

## Comparator

On Linux, use a separate clean checkout with no existing `.lake` directory. Install Bubblewrap, Git and the pinned Lean toolchain. Review the [configuration](comparator.json), [challenge](Comparator/I_II/Challenge.lean) and [statement data](Comparator/I_II/statement.jsonl) before running the comparison as an unprivileged user.

```sh
lake comparator --config=results/epi-i-ii/comparator.json --json
```

The challenge reconstructs the reference proposition from a fixed expression graph. It imports Lean, Mathlib and the [data reader](Comparator/I_II/SpecData.lean). Only the challenge constructs its target with `sorryAx`. The challenge library is excluded from the default build. Comparator checks `EPI.I_II.simultaneous_explicit` in `EPI.I_II.Explicit` for agreement with the reference, compliance with the three-axiom restriction and acceptance by Lean’s kernel.

Keep the first two Mathlib imports in the challenge in the order shown. In the pinned revision, [CommSq](https://github.com/leanprover-community/mathlib4/blob/a7bad5ae42e320dcf36ebf887120108d5239c727/Mathlib/CategoryTheory/Abelian/CommSq.lean#L42) and [Monomorphisms](https://github.com/leanprover-community/mathlib4/blob/a7bad5ae42e320dcf36ebf887120108d5239c727/Mathlib/CategoryTheory/Abelian/Monomorphisms.lean#L32) declare the same named instances with different proofs. Comparator also compares those proofs.

See [third-party notices](../../THIRD_PARTY.md) for adapted code and its attribution.
