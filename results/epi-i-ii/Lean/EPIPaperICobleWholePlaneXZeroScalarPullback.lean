import EPIPaperICobleWholePlaneXZeroConstants
/-! The one scalar on the entire true plane X0 chart remains the
same structural scalar on every actual preimage and field point.
No arbitrary scale is chosen separately on smaller opens. -/
noncomputable section
namespace EPIPaperI.CobleWholePlaneXZeroConstants
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev P := Proj (planeGrading K)
private abbrev U := XZeroOpen K
private abbrev p := Proj.toSpecCoeff (planeGrading K)
private abbrev C₀ := CommRingCat.of K

theorem actual_plane_Xzero_scalar_restrict {X : Scheme.{u}}
    (f : X ⟶ P K) (V W : X.Opens) (hV : V ≤ f ⁻¹ᵁ U K) (hW : W ≤ V)
    (c : K) :
    X.presheaf.map (homOfLE hW).op
      (f.appLE (U K) V hV (actualPlaneXZeroBaseScalar K c)) =
      f.appLE (U K) W (hW.trans hV) (actualPlaneXZeroBaseScalar K c) :=
  ConcreteCategory.congr_hom (f.appLE_map hV (homOfLE hW).op) _

theorem actual_plane_Xzero_scalar_of_composite {X : Scheme.{u}}
    (f : X ⟶ P K) (b : X ⟶ Spec (C₀ K)) (hb : f≫p K=b)
    (V : X.Opens) (hV : V≤f ⁻¹ᵁ U K) (c : K) :
    f.appLE (U K) V hV (actualPlaneXZeroBaseScalar K c) =
      b.appLE ⊤ V le_top ((Scheme.ΓSpecIso (C₀ K)).inv c) := by
  let s := (Scheme.ΓSpecIso (C₀ K)).inv c
  have h := Scheme.Hom.appLE_comp_appLE f (p K) ⊤ (U K) V le_top hV
  have h' : (f≫p K).appLE ⊤ V le_top=b.appLE ⊤ V le_top := by
    subst b
    rfl
  exact ConcreteCategory.congr_hom (h.trans h') s

theorem actual_plane_Xzero_scalar_field_point
    (f : Spec (C₀ K) ⟶ P K) (hb : f≫p K=𝟙 _)
    (hf : (⊤ : (Spec (C₀ K)).Opens)≤f ⁻¹ᵁ U K) (c : K) :
    (Scheme.ΓSpecIso (C₀ K)).hom
      (f.appLE (U K) ⊤ hf (actualPlaneXZeroBaseScalar K c)) = c := by
  have h := actual_plane_Xzero_scalar_of_composite K f (𝟙 _) hb ⊤ hf c
  have hId : (𝟙 _ : Spec (C₀ K) ⟶ Spec (C₀ K)).appLE ⊤ ⊤ le_top = 𝟙 _ := by
    exact (Scheme.Hom.appLE_eq_app (𝟙 (Spec (C₀ K))) (U := ⊤)).trans
      (Scheme.Hom.id_app ⊤)
  exact (congrArg (Scheme.ΓSpecIso (C₀ K)).hom.hom
    (h.trans (ConcreteCategory.congr_hom hId _))).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (C₀ K)).inv_hom_id c)

end EPIPaperI.CobleWholePlaneXZeroConstants
