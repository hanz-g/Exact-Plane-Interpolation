import EPIPaperISexticOriginalNormalizationPrincipalPartsFiniteSupport
import EPIPaperISexticOriginalNormalizationPrincipalPartsLocalRepresentatives

/-! Every global section of the actual principal-parts cokernel has
local representatives in the same original generic field. Their
possibly nonzero values pull back to a finite, nongeneric set on the
actual original normalization source. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev Q := LiteralSexticQuotientProj K
private abbrev P := Proj (grade K)
private abbrev f := literalSexticOriginalToQuotient K
private abbrev R := originalCurveRationalSheaf K
private abbrev Parts := originalNormalizationPrincipalPartsSheaf K
private abbrev proj : R K ⟶ Parts K := cokernel.π (originalNormalizationToCurveRationalSheaf K)

def OriginalNormalizationRationalRepresentative
    (s : (Parts K).obj.obj (op ⊤)) (y : Q K) (r : (Q K).functionField) : Prop :=
  ∃ (W : (Q K).Opens) (_ : y ∈ W) (hη : genericPoint (Q K) ∈ W)
    (a : (R K).obj.obj (op W)),
    (proj K).hom.app (op W) a = (Parts K).obj.map
      (homOfLE (le_top : W ≤ ⊤)).op s ∧
    (eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K W hη)) a = r

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationPrincipalParts_finite_rationalRepresentatives
    (s : (Parts K).obj.obj (op ⊤)) :
    ∃ (S : Finset (P K)) (r : Q K → (Q K).functionField),
      (∀ x ∈ S, x ≠ genericPoint (P K)) ∧
      (∀ x, x ∉ S → r (f K x) = 0) ∧
      ∀ y, OriginalNormalizationRationalRepresentative K s y (r y) := by
  classical
  obtain ⟨V, hVη, hV⟩ := originalNormalizationPrincipalParts_global_section_vanishes_near_generic K s
  change genericPoint (Q K) ∈ V at hVη
  have hl (y : Q K) : ∃ r : (Q K).functionField,
      (y ∈ V → r = 0) ∧ OriginalNormalizationRationalRepresentative K s y r := by
    by_cases hy : y ∈ V
    · let a : (R K).obj.obj (op V) := 0
      let d : (R K).obj.obj (op V) ⟶ AddCommGrpCat.of (Q K).functionField :=
        eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K V hVη)
      exact ⟨0, fun _ => rfl, V, hy, hVη, a,
        ((proj K).hom.app (op V)).hom.map_zero.trans hV.symm, d.hom.map_zero⟩
    · obtain ⟨W, hyW, i, a, h⟩ :=
        originalNormalizationPrincipalParts_section_lifts_locally K ⊤ y (Set.mem_univ y) s
      have hηW : genericPoint (Q K) ∈ W :=
        ((genericPoint_spec (Q K)).mem_open_set_iff W.isOpen).mpr
          ⟨y, Set.mem_univ y, hyW⟩
      let d : (R K).obj.obj (op W) ⟶ AddCommGrpCat.of (Q K).functionField :=
        eqToHom (originalCurveRationalSheaf_obj_of_generic_mem K W hηW)
      have ei : i = homOfLE (le_top : W ≤ ⊤) := Subsingleton.elim _ _
      refine ⟨d a, fun e => (hy e).elim, W, hyW, hηW, a, ?_, rfl⟩
      exact h.trans (congrArg (fun j : W ⟶ (⊤ : (Q K).Opens) => (Parts K).obj.map j.op s) ei)
  choose r hr using hl
  let Z : Set (P K) := (fun x : P K => f K x) ⁻¹' (V : Set (Q K))ᶜ
  have hZ : IsClosed Z := V.isOpen.isClosed_compl.preimage (f K).continuous
  have hηZ : genericPoint (P K) ∉ Z := fun h =>
    ((congrArg (fun y : Q K => y ∉ V) (literalSexticOriginalToQuotient_mapsGeneric K)).mp h) hVη
  let hF := originalBinaryProj_closed_omitting_generic_finite K Z hZ hηZ
  let S := hF.toFinset
  refine ⟨S, r, ?_, ?_, fun y => (hr y).2⟩
  · intro x hx he
    have hxZ : x ∈ Z := hF.mem_toFinset.mp hx
    exact hηZ ((congrArg (fun z : P K => z ∈ Z) he).mp hxZ)
  · intro x hx
    apply (hr (f K x)).1
    by_contra hn
    exact hx (hF.mem_toFinset.mpr hn)

end EPIPaperISexticProj
