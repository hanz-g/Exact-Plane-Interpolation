import EPIPaperISexticOriginalCobleActualSexticRatioSections

/-! Structural naturality for an arbitrary true original affine plane
fraction, on each of the three true binary normalization charts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev S := Proj (grade K)
private abbrev P := Proj (planeGrade K)
private abbrev n := literalSexticOriginalToPlane K
private abbrev U (j : Fin 3) := Proj.basicOpen (grade K) (forms K j)
private abbrev V (j : Fin 3) := Proj.basicOpen (planeGrade K) (planeY K j)

theorem originalCoblePlaneFraction_on_actual_normalization_standard_open (j : Fin 3)
    (z : PlaneChart K j)
    (hn : U K j ≤ (n K) ⁻¹ᵁ V K j) :
    (n K).appLE (V K j) (U K j) hn
      (Proj.awayToSection (planeGrade K) (planeY K j) z) =
      Proj.awayToSection (grade K) (forms K j) (literalPullback K j z) := by
  let A := CommRingCat.of (FormChart K j)
  let B := CommRingCat.of (PlaneChart K j)
  let a := literalSourceChartInclusion K j
  let b := literalSexticOriginalPlaneInclusion K j
  let φ : B ⟶ A := CommRingCat.ofHom (literalPullback K j)
  let q := Spec.map φ
  let u := U K j
  let v := V K j
  let g := n K
  let ha : (⊤ : (Spec A).Opens) ≤ a ⁻¹ᵁ u :=
    Proj.top_le_awayι_preimage_basicOpen (forms_grade K j) (by decide : 0 < 6)
  let hb : (⊤ : (Spec B).Opens) ≤ b ⁻¹ᵁ v :=
    Proj.top_le_awayι_preimage_basicOpen (planeY_grade K j) Nat.zero_lt_one
  let h₁ : (⊤ : (Spec A).Opens) ≤ (a ≫ g) ⁻¹ᵁ v :=
    ha.trans (a.preimage_mono hn)
  let h₂ : (⊤ : (Spec A).Opens) ≤ (q ≫ b) ⁻¹ᵁ v := by
    change (⊤ : (Spec A).Opens) ≤ q ⁻¹ᵁ (b ⁻¹ᵁ v)
    exact (q.preimage_top).symm.le.trans (q.preimage_mono hb)
  let e := Proj.basicOpenIsoAway (grade K) (forms K j) (forms_grade K j) (by decide : 0 < 6)
  let δ := a.appLE u ⊤ ha
  let ξ := Scheme.ΓSpecIso A
  let z' := literalPullback K j z
  let ρ : Γ(P K,v) ⟶ Γ(S K,u) := g.appLE v u hn
  have hδ : e.hom ≫ δ = ξ.inv :=
    Proj.awayToSection_comp_awayι_appLE (forms_grade K j) (by decide : 0 < 6)
  have hδ' : δ = e.inv ≫ ξ.inv :=
    (e.inv_hom_id_assoc δ).symm.trans (congrArg (fun f => e.inv ≫ f) hδ)
  let _ : IsIso δ :=
    (congrArg (fun f => IsIso f) hδ').mpr (inferInstance : IsIso (e.inv ≫ ξ.inv))
  have he : a ≫ g = q ≫ b := literalSexticOriginalToPlane_chart K j
  have hApp : ρ ≫ δ = (q ≫ b).appLE v ⊤ h₂ :=
    (Scheme.Hom.appLE_comp_appLE a g v u ⊤ hn ha).trans
      (@Scheme.Hom.congr_appLE _ _ (a ≫ g) (q ≫ b) he v ⊤ h₁ h₂)
  apply (ConcreteCategory.bijective_of_isIso δ).1
  calc
    _ = (q ≫ b).appLE v ⊤ h₂ (Proj.awayToSection (planeGrade K) (planeY K j) z) :=
      ConcreteCategory.congr_hom hApp _
    _ = ((Scheme.ΓSpecIso B).inv ≫ q.appTop) z :=
      Proj.comp_awayι_appLE_awayToSection (planeY_grade K j) Nat.zero_lt_one q h₂ z
    _ = ξ.inv (φ z) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ).symm z
    _ = δ (Proj.awayToSection (grade K) (forms K j) z') :=
      (ConcreteCategory.congr_hom hδ z').symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
