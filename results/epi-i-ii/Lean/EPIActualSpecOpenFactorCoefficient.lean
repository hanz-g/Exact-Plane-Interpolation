import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Compare native Spec chart coefficients and the global sections
of the same morphism factored through an actual ambient open. -/
noncomputable section
namespace EPI.ActualSpecOpenFactorCoefficient
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem top_equiv_inv {S : Scheme.{u}} (U : S.Opens)
    (e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    U.topIso.inv = U.ι.appLE U ⊤ e := by
  rw [Scheme.Opens.ι_appLE]
  change S.presheaf.map (eqToHom U.ι_image_top).op = _
  exact congrArg S.presheaf.map (Subsingleton.elim _ _)

private theorem typed_top_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens)≤f⁻¹ᵁ (⊤ : Y.Opens)) :
    f.appLE ⊤ ⊤ e=f.appTop := by
  exact Scheme.Hom.appLE_eq_app (U := (⊤ : Y.Opens)) f

theorem actual_Spec_open_factor_coefficient
    {X : Scheme.{u}} (U : X.Opens) {B L : CommRingCat.{u}}
    (b : Spec B ⟶ X) (k : B ⟶ L) (g : Spec L ⟶ U.toScheme)
    (hb : (⊤ : (Spec B).Opens)≤b⁻¹ᵁ U)
    (h : g≫U.ι=Spec.map k≫b) (s : Γ(X,U)) :
    (Scheme.ΓSpecIso L).hom (g.appTop (U.topIso.inv s)) =
      k ((Scheme.ΓSpecIso B).hom (b.appLE U ⊤ hb s)) := by
  let hi : (⊤ : U.toScheme.Opens)≤U.ι⁻¹ᵁ U := U.ι_preimage_self.ge
  let hg : (⊤ : (Spec L).Opens)≤g⁻¹ᵁ (⊤ : U.toScheme.Opens) := le_rfl
  let hk : (⊤ : (Spec L).Opens)≤(Spec.map k)⁻¹ᵁ (⊤ : (Spec B).Opens) := le_rfl
  have hL := Scheme.Hom.appLE_comp_appLE g U.ι U ⊤ ⊤ hi hg
  have hR := Scheme.Hom.appLE_comp_appLE (Spec.map k) b U ⊤ ⊤ hb hk
  have hL' := (congrArg (U.topIso.inv≫·) (typed_top_appLE g hg).symm).trans
    ((congrArg (·≫g.appLE ⊤ ⊤ hg) (top_equiv_inv U hi)).trans hL)
  have hR' := (congrArg (b.appLE U ⊤ hb≫·) (typed_top_appLE (Spec.map k) hk).symm).trans hR
  have hEq : U.topIso.inv≫g.appTop = b.appLE U ⊤ hb≫(Spec.map k).appTop :=
    hL'.trans ((Scheme.Hom.congr_appLE _ h U ⊤ _ _).trans hR'.symm)
  have hRead := ConcreteCategory.congr_hom hEq s
  have hNat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality k)
    (b.appLE U ⊤ hb s)
  exact (congrArg (Scheme.ΓSpecIso L).hom hRead).trans hNat

end EPI.ActualSpecOpenFactorCoefficient
