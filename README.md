# Exact Plane Interpolation

Lean 4 formalizations for the *Exact Plane Interpolation* series and related results on plane linear systems.

## Results

The [joint theorem for I–II](results/epi-i-ii/README.md) is `EPI.I_II.simultaneous_explicit`. Its first three components concern Paper I and its last three concern Paper II.

| Paper | Manuscript index | Components of the joint theorem |
| --- | --- | --- |
| I | [SHGH at and near the Ten-Point Nagata Direction](results/epi-i-ii/Statements.md#paper-i) | Simultaneous minimality, existence, the marked construction and two-contact estimates |
| II | [Biran-Type Gluing and Collisions of Fat Points](results/epi-i-ii/Statements.md#paper-ii) | Gluing, transport and simultaneous bounds |

The [guide to the six projections](results/epi-i-ii/README.md#using-the-theorem) explains the hypotheses and links to the statements before expansion. The [supplementary results](results/epi-i-ii/Statements.md#supplementary-results) include the fixed-frame construction for I.2.6.

GitHub truncates some large directory listings. Follow the links in the [manuscript index](results/epi-i-ii/Statements.md) to open individual proofs, or clone the repository to browse the full source tree.

## Getting started

The source files for I–II occupy about 1 GB, including the numerical certificates. A full build requires substantial additional disk space, memory and time. To read the statements without building, start with the [joint theorem](results/epi-i-ii/Lean/EPI/I_II/Explicit.lean) and the [guide to its six components](results/epi-i-ii/README.md#using-the-theorem).

Run the following commands at the repository root with the [pinned Lean toolchain](lean-toolchain). The first build needs access to the dependencies in the [Lake manifest](lake-manifest.json).

```sh
lake build EPI.I_II.Explicit
lake env lean -s65536 results/epi-i-ii/checks/Explicit.lean
```

For example, the second component of the [joint theorem](results/epi-i-ii/Lean/EPI/I_II/Explicit.lean) gives a single ordered tuple of ten distinct complex projective points at which the space of forms has minimum dimension for every degree and multiplicity vector.

```lean
import EPI.I_II.Explicit

set_option maxRecDepth 65536 in
example : ∃ P, EPI.I_II.Explicit.Minimum.Minimal P :=
  EPI.I_II.simultaneous_explicit.2.1
```

See [building and checking I–II](results/epi-i-ii/README.md#building-and-checking) for the public declaration list and the [reference check](results/epi-i-ii/README.md#reference-check). The separate [Comparator challenge](results/epi-i-ii/README.md#comparator) targets just the joint theorem.

## Citation and license

When citing a formalized result, specify the paper, the Lean declaration and the tag or commit of this [repository](https://github.com/hanz-g/Exact-Plane-Interpolation).

The code is available under the [Apache License 2.0](LICENSE). See the [third-party notices](THIRD_PARTY.md) for adaptations from Homogeneous-SHGH36 and TauCeti.
