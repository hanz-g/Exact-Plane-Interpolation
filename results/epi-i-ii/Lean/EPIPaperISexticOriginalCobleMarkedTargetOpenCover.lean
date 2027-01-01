import EPIPaperISexticOriginalCoblePlaneCenters

/-! The original marked complement and the standard A open cover the
original sextic. This does not depend on either normalization or blow-up. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem originalCobleY0SpecInclusion_opensRange :
    (originalY0SpecInclusion K).opensRange = literalSexticQuotientY0Open K := by
  let A := literalSexticQuotientY0Open K
  change ((literalSexticQuotientY0ChartIso K).inv ≫ A.ι).opensRange = A
  exact (Scheme.Hom.opensRange_comp_of_isIso _ A.ι).trans A.opensRange_ι

variable [CharZero K] [IsAlgClosed K]

/-- The two ways of deleting the exact original marks agree on the same Q. -/
theorem originalCobleMarkedPlaneComplement_preimage_mem_iff
    (x : LiteralSexticQuotientProj K) :
    x ∈ ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K) ↔
      x ∉ Set.range (originalY0MarkedPoint K) := by
  let Q := LiteralSexticQuotientProj K
  let q := literalSexticOriginalQuotientToPlane K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  constructor
  · intro hx
    have hq : q x ∈ originalCobleMarkedPlaneComplement K :=
      (Scheme.Hom.mem_preimage q).mp hx
    have hneq : ∀ i, q x ≠ q (originalY0MarkedPoint K i) :=
      (originalCobleMarkedPlaneComplement_mem K (q x)).mp hq
    rintro ⟨i,hi⟩
    exact hneq i (congrArg (fun y : Q => q y) hi.symm)
  · intro hx
    apply (Scheme.Hom.mem_preimage q).mpr
    apply (originalCobleMarkedPlaneComplement_mem K (q x)).mpr
    intro i hi
    exact hx ⟨i, q.isClosedEmbedding.injective hi.symm⟩

theorem originalCobleMarkedPlaneComplement_preimage_sup_Y0 :
    literalSexticQuotientY0Open K ⊔
      ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K) = ⊤ := by
  let Q := LiteralSexticQuotientProj K
  let A := literalSexticQuotientY0Open K
  let V := ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)
  let j := originalY0SpecInclusion K
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (originalY0SpecInclusion K))
  have hj : j.opensRange = A := originalCobleY0SpecInclusion_opensRange K
  apply top_unique
  intro x _
  change x ∈ A ∨ x ∈ V
  by_cases hx : x ∈ Set.range (originalY0MarkedPoint K)
  · obtain ⟨i,hi⟩ := hx
    have hxA : x ∈ j.opensRange :=
      Scheme.Hom.mem_opensRange.mpr ⟨imagePoint K i, hi⟩
    exact Or.inl ((congrArg (fun U : Q.Opens => x ∈ U) hj).mp hxA)
  · exact Or.inr ((originalCobleMarkedPlaneComplement_preimage_mem_iff K x).mpr hx)

end EPIPaperISexticProj.E0AlgebraicSpecialization
