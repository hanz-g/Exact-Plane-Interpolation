import EPIPaperISexticOriginalCobleOriginalGammaAExceptionalIdeal

/-! The genuine normalization chart Γ_A is exactly the inverse image of
D(formA) under the already verified original Γ≅binary Proj. This is the
actual reference open for the complementary physical axis refinement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleGammaConormalAChart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleGammaConormalAChart_range_binary :
    (originalCobleGammaConormalAChart K).opensRange =
      (originalCobleStrictTransformIsoSource K).hom⁻¹ᵁ Proj.basicOpen (grade K) (formA K) := by
  let e := originalCobleStrictTransformIsoSource K
  let b := literalSourceChartInclusion K 0
  let a := originalCobleGammaConormalAChart K
  have hb : b.opensRange=Proj.basicOpen (grade K) (formA K) :=
    Proj.opensRange_awayι (grade K) (forms K 0) (forms_grade K 0) (by decide : 0<6)
  have ha : a≫e.hom=b := by
    change (b≫e.inv)≫e.hom=b
    rw [Category.assoc,e.inv_hom_id,Category.comp_id]
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp hx
    have h : b z=e.hom x := (congrArg (fun m => m z) ha).symm.trans
      ((Scheme.Hom.comp_apply a e.hom z).trans (congrArg e.hom hz))
    exact (Scheme.Hom.mem_preimage e.hom).mpr
      ((congrArg (fun V => e.hom x∈V) hb).mp (Scheme.Hom.mem_opensRange.mpr ⟨z,h⟩))
  · intro hx
    have hx' : e.hom x∈b.opensRange :=
      (congrArg (fun V => e.hom x∈V) hb).mpr ((Scheme.Hom.mem_preimage e.hom).mp hx)
    obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp hx'
    have h : e.hom (a z)=e.hom x := (Scheme.Hom.comp_apply a e.hom z).symm.trans
      ((congrArg (fun m => m z) ha).trans hz)
    let _ : IsIso e.hom := e.isIso_hom
    let _ : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
    have he : Function.Injective e.hom := e.hom.isOpenEmbedding.injective
    exact Scheme.Hom.mem_opensRange.mpr ⟨z,he h⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
