import EPIPaperICobleWholePlaneXZeroScalarPullback
/-! Transport the same single plane scalar through an arbitrary actual
chain of scheme arrows and chosen preimage opens, with the precise
structural coefficient map to the original field. -/
noncomputable section
namespace EPIPaperI.CobleWholePlaneXZeroConstants
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev P := Proj (planeGrading K)
private abbrev U := XZeroOpen K
private abbrev p := Proj.toSpecCoeff (planeGrading K)
private abbrev C₀ := CommRingCat.of K

theorem actual_plane_Xzero_scalar_one_pullback {X Y : Scheme.{u}}
    (f : X ⟶ P K) (a : Y ⟶ X) (b : Y ⟶ Spec (C₀ K))
    (hb : (a≫f)≫p K=b)
    (V : X.Opens) (W : Y.Opens) (hV : V≤f ⁻¹ᵁ U K)
    (hW : W≤a ⁻¹ᵁ V) (c : K) :
    a.appLE V W hW (f.appLE (U K) V hV (actualPlaneXZeroBaseScalar K c)) =
      b.appLE ⊤ W le_top ((Scheme.ΓSpecIso (C₀ K)).inv c) := by
  let h : W≤(a≫f)⁻¹ᵁ U K := by
    rw [Scheme.Hom.comp_preimage]
    exact hW.trans (a.preimage_mono hV)
  let s := actualPlaneXZeroBaseScalar K c
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE a f (U K) V W hV hW) s).trans
    (actual_plane_Xzero_scalar_of_composite K (a≫f) b hb W h c)

theorem actual_plane_Xzero_scalar_chain {X Y Z : Scheme.{u}}
    (f : X ⟶ P K) (a : Y ⟶ X) (g : Z ⟶ Y) (b : Z ⟶ Spec (C₀ K))
    (hb : ((g≫a)≫f)≫p K=b)
    (V : X.Opens) (S : Y.Opens) (T : Z.Opens)
    (hV : V≤f ⁻¹ᵁ U K) (hS : S≤a ⁻¹ᵁ V) (hT : T≤g ⁻¹ᵁ S) (c : K) :
    g.appLE S T hT (a.appLE V S hS (f.appLE (U K) V hV (actualPlaneXZeroBaseScalar K c))) =
      b.appLE ⊤ T le_top ((Scheme.ΓSpecIso (C₀ K)).inv c) := by
  let hTV : T≤(g≫a)⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage]
    exact hT.trans (g.preimage_mono hS)
  let hTP : T≤((g≫a)≫f)⁻¹ᵁ U K := by
    rw [Scheme.Hom.comp_preimage]
    exact hTV.trans ((g≫a).preimage_mono hV)
  let s := actualPlaneXZeroBaseScalar K c
  have h₁ := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE g a V S T hS hT) (f.appLE (U K) V hV s)
  have h₂ := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE (g≫a) f (U K) V T hV hTV) s
  exact h₁.trans (h₂.trans (actual_plane_Xzero_scalar_of_composite K ((g≫a)≫f) b hb T hTP c))

theorem actual_structural_K_scalar_field_read {X : Scheme.{u}}
    (b : X ⟶ Spec (C₀ K)) (x : Spec (C₀ K) ⟶ X)
    (hx : x≫b=𝟙 _) (V : X.Opens)
    (hV : (⊤ : (Spec (C₀ K)).Opens)≤x ⁻¹ᵁ V) (c : K) :
    (Scheme.ΓSpecIso (C₀ K)).hom
      (x.appLE V ⊤ hV (b.appLE ⊤ V le_top ((Scheme.ΓSpecIso (C₀ K)).inv c))) = c := by
  let s := (Scheme.ΓSpecIso (C₀ K)).inv c
  have h₁ := Scheme.Hom.appLE_comp_appLE x b ⊤ V ⊤ le_top hV
  have h₂ : (x≫b).appLE ⊤ ⊤ le_top=𝟙 _ := by
    rw [hx]
    exact (Scheme.Hom.appLE_eq_app (𝟙 (Spec (C₀ K))) (U := ⊤)).trans
      (Scheme.Hom.id_app ⊤)
  exact (congrArg (Scheme.ΓSpecIso (C₀ K)).hom.hom
    (ConcreteCategory.congr_hom (h₁.trans h₂) s)).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (C₀ K)).inv_hom_id c)
end EPIPaperI.CobleWholePlaneXZeroConstants
