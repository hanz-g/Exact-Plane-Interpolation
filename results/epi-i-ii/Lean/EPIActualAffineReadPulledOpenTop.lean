import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIActualAffineOpenSpecRingRead

/-! A coefficient pulled along an actual map and read by a Spec chart
equals its value under any actual lift of the chart into the original
open. This applies to the genuine closed fibre, including coefficients
whose images vanish. -/
noncomputable section
namespace EPI.ActualAffineOpenSpecRingRead
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem open_top_read_eq_appLE {X : Scheme.{u}} (T : X.Opens) :
    T.topIso.inv = T.ι.appLE T ⊤ T.ι_preimage_self.ge := by
  let j : (T.ι ''ᵁ (⊤ : T.toScheme.Opens)) ⟶ T := homOfLE (T.ι_image_le ⊤)
  let k : (T.ι ''ᵁ (⊤ : T.toScheme.Opens)) ⟶ T := eqToHom T.ι_image_top
  have h₀ : T.ι.appLE T ⊤ T.ι_preimage_self.ge = X.presheaf.map j.op :=
    T.ι_appLE T ⊤ T.ι_preimage_self.ge
  have h₁ : T.topIso.inv = X.presheaf.map k.op := by
    rw [Scheme.Opens.topIso_inv]
    exact congrArg (fun l : (T.ι ''ᵁ (⊤ : T.toScheme.Opens)) ⟶ T => X.presheaf.map l.op)
      (Subsingleton.elim _ _)
  exact (h₀.trans ((congrArg (fun i : (T.ι ''ᵁ (⊤ : T.toScheme.Opens)) ⟶ T => X.presheaf.map i.op)
    (Subsingleton.elim j k)).trans h₁.symm)).symm

theorem actual_affine_read_pullback_through_open_top_lift
    {B : CommRingCat.{u}} {X Y : Scheme.{u}} (f : Y ⟶ X)
    (T : X.Opens) (d : Spec B ⟶ Y) (m : Spec B ⟶ T.toScheme)
    (hm : m ≫ T.ι = d ≫ f) (hd : (⊤ : (Spec B).Opens) ≤ d ⁻¹ᵁ (f ⁻¹ᵁ T))
    (z : Γ(X,T)) :
    (Scheme.ΓSpecIso B).hom (d.appLE (f ⁻¹ᵁ T) ⊤ hd (f.app T z)) =
      (Scheme.ΓSpecIso B).hom (m.appTop (T.topIso.inv z)) := by
  let hu : (⊤ : T.toScheme.Opens) ≤ T.ι ⁻¹ᵁ T := T.ι_preimage_self.ge
  let hv : (⊤ : (Spec B).Opens) ≤ m ⁻¹ᵁ (⊤ : T.toScheme.Opens) := m.preimage_top.ge
  have hComp : T.ι.appLE T ⊤ hu ≫ m.appLE ⊤ ⊤ hv =
      (m ≫ T.ι).appLE T ⊤ (hv.trans (m.preimage_mono hu)) :=
    Scheme.Hom.appLE_comp_appLE m T.ι T ⊤ ⊤ hu hv
  have hM : T.topIso.inv ≫ m.appTop = (d ≫ f).appLE T ⊤ hd :=
    (congrArg₂ (· ≫ ·) (open_top_read_eq_appLE T) (m.appLE_eq_app (U := ⊤)).symm).trans
      (hComp.trans (Scheme.Hom.congr_appLE _ hm T ⊤ _ hd))
  have hL : f.app T ≫ d.appLE (f ⁻¹ᵁ T) ⊤ hd = (d ≫ f).appLE T ⊤ hd :=
    (Scheme.Hom.comp_appLE d f T ⊤ hd).symm
  exact congrArg (Scheme.ΓSpecIso B).hom (ConcreteCategory.congr_hom (hL.trans hM.symm) z)

end EPI.ActualAffineOpenSpecRingRead
