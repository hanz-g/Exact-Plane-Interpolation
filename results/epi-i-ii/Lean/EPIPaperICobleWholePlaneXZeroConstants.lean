import EPIPaperICriticalProperRelativeProjectiveX0Affine
import Mathlib.Algebra.MvPolynomial.Nilpotent
/-! Every unit on the full original standard plane chart D(X₀)
is a unique nonzero scalar from the actual base field. This is
the true whole A² chart, not a smaller punctured localization. -/
noncomputable section
namespace EPIPaperI.CobleWholePlaneXZeroConstants
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
private abbrev P := Proj (planeGrading K)
private abbrev U := XZeroOpen K
private abbrev B := CommRingCat.of (MvPolynomial (Fin 2) K)
private abbrev C₀ := CommRingCat.of K
private abbrev j := xZeroParameterization K
private abbrev p := Proj.toSpecCoeff (planeGrading K)
private abbrev h := top_le_xZeroParameterization_preimage K
def actualPlaneXZeroFullRead : Γ(P K,U K) →+* MvPolynomial (Fin 2) K :=
  (Scheme.ΓSpecIso (B K)).hom.hom.comp ((j K).appLE (U K) ⊤ (h K)).hom

def actualPlaneXZeroBaseScalar : K →+* Γ(P K,U K) :=
  ((p K).appLE ⊤ (U K) le_top).hom.comp (Scheme.ΓSpecIso (C₀ K)).inv.hom

theorem actual_full_plane_XZero_read_injective : Function.Injective (actualPlaneXZeroFullRead K) := by
  let _ : IsOpenImmersion (j K) := xZeroParameterization_isOpenImmersion K
  have hR : (j K).opensRange=U K := by
    let e := projectiveXZeroAffineIso K
    have hEq : e.hom≫(U K).ι=j K := projectiveXZeroAffineIso_hom_over_actual_plane K
    have hSet : Set.range (e.hom≫(U K).ι) = Set.range (j K) :=
      congrArg (fun f : Spec (B K) ⟶ P K => Set.range f) hEq
    have hRange : (e.hom≫(U K).ι).opensRange=U K :=
      (Scheme.Hom.opensRange_comp_of_isIso e.hom (U K).ι).trans (Scheme.Opens.opensRange_ι (U K))
    exact TopologicalSpace.Opens.ext (hSet.symm.trans (congrArg (fun V : (P K).Opens => (V : Set (P K))) hRange))
  let _ : IsIso ((j K).app (U K)) := (j K).isIso_app (U K) hR.ge
  let i : (⊤ : (Spec (B K)).Opens) ⟶ (j K) ⁻¹ᵁ U K := homOfLE (h K)
  have hi : i=eqToHom (top_unique (h K)).symm := Subsingleton.elim _ _
  let _ : IsIso ((Spec (B K)).presheaf.map i.op) := by
    rw [hi,eqToHom_op]
    exact Functor.map_isIso _ _
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (B K)).hom).injective.comp
    ((ConcreteCategory.bijective_of_isIso ((Spec (B K)).presheaf.map i.op)).injective.comp
      (ConcreteCategory.bijective_of_isIso ((j K).app (U K))).injective)

theorem actual_full_plane_XZero_scalar_read (c : K) :
    actualPlaneXZeroFullRead K (actualPlaneXZeroBaseScalar K c) = MvPolynomial.C c := by
  let s := (Scheme.ΓSpecIso (C₀ K)).inv c
  let k : C₀ K ⟶ B K := CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
  have h₁ := Scheme.Hom.appLE_comp_appLE (j K) (p K) ⊤ (U K) ⊤ le_top (h K)
  have h₂ : ((j K)≫(p K)).appLE ⊤ ⊤ le_top = (Spec.map k).appTop := by
    rw [xZeroParameterization_over_base]
    exact Scheme.Hom.appLE_eq_app (Spec.map k)
  have h₃ := ConcreteCategory.congr_hom (h₁.trans h₂) s
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality k) s
  have hc : (Scheme.ΓSpecIso (C₀ K)).hom s = c :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (C₀ K)).inv_hom_id c
  exact (congrArg (Scheme.ΓSpecIso (B K)).hom.hom h₃).trans (hn.trans (congrArg k.hom hc))

theorem actual_full_plane_XZero_unit_is_base_constant (r : Γ(P K,U K)) (hr : IsUnit r) :
    ∃ c : K, c≠0 ∧ r=actualPlaneXZeroBaseScalar K c := by
  have h := hr.map (actualPlaneXZeroFullRead K)
  obtain ⟨c,hc,hEq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  exact ⟨c,isUnit_iff_ne_zero.mp hc,(actual_full_plane_XZero_read_injective K)
    (hEq.trans (actual_full_plane_XZero_scalar_read K c).symm)⟩

end EPIPaperI.CobleWholePlaneXZeroConstants
