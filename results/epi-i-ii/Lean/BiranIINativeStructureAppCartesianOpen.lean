import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Transfer the actual top coefficient map on a Cartesian open chart
to the original structure-section map on its literal range. This
is the same restriction comparison for the marked and off-center arms. -/
namespace BiranII.NativeStructureAppCartesianOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem range_appLE_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (hr : f.opensRange = U) (hU : ⊤ ≤ f ⁻¹ᵁ U) :
    IsIso (f.appLE U ⊤ hU) := by
  let _ : IsIso (f.app U) := f.isIso_app U hr.ge
  let j : (⊤ : X.Opens) ⟶ f ⁻¹ᵁ U := homOfLE hU
  have hj : j = eqToHom (top_unique hU).symm := Subsingleton.elim _ _
  let _ : IsIso (X.presheaf.map j.op) := by
    rw [hj,eqToHom_op]
    exact Functor.map_isIso _ _
  exact inferInstanceAs (IsIso (f.app U ≫ X.presheaf.map j.op))

theorem actual_structure_app_of_native_open_chart
    {X Y T S : Scheme.{u}} (p : X ⟶ Y) (q : T ⟶ S)
    (u : S ⟶ Y) [IsOpenImmersion u] (j : T ⟶ X) [IsOpenImmersion j]
    (H : IsPullback q j u p) (U : Y.Opens) (hr : u.opensRange = U)
    (hq : IsIso q.appTop) : IsIso (p.app U) := by
  have hj : j.opensRange = p ⁻¹ᵁ U := by
    calc
      _ = (H.flip.isoPullback.inv ≫ j).opensRange :=
        (Scheme.Hom.opensRange_comp_of_isIso H.flip.isoPullback.inv j).symm
      _ = (pullback.fst p u).opensRange := by
        apply TopologicalSpace.Opens.ext
        rw [Scheme.Hom.coe_opensRange,Scheme.Hom.coe_opensRange,H.flip.isoPullback_inv_fst]
      _ = _ := by rw [Scheme.Hom.opensRange_pullbackFst,hr]
  have hu : (⊤ : S.Opens) ≤ u ⁻¹ᵁ U := by
    rw [← hr,u.preimage_opensRange]
  have hjtop : (⊤ : T.Opens) ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    rw [← hj,j.preimage_opensRange]
  let _ : IsIso (u.appLE U ⊤ hu) := range_appLE_iso u U hr hu
  let _ : IsIso (j.appLE (p ⁻¹ᵁ U) ⊤ hjtop) := range_appLE_iso j _ hj hjtop
  let _ : IsIso q.appTop := hq
  have hqtop : (⊤ : T.Opens) ≤ q ⁻¹ᵁ (⊤ : S.Opens) := le_top
  have hqapp : q.appLE ⊤ ⊤ hqtop = q.appTop := Scheme.Hom.appLE_eq_app q
  have hSquare : p.app U ≫ j.appLE (p ⁻¹ᵁ U) ⊤ hjtop =
      u.appLE U ⊤ hu ≫ q.appTop := by
    have h1 := Scheme.Hom.appLE_comp_appLE j p U (p ⁻¹ᵁ U) ⊤ le_rfl hjtop
    have h2 := Scheme.Hom.appLE_comp_appLE q u U ⊤ ⊤ hu hqtop
    rw [Scheme.Hom.appLE_eq_app] at h1
    rw [hqapp] at h2
    exact h1.trans ((Scheme.Hom.congr_appLE _ H.w.symm U ⊤ _ _).trans h2.symm)
  let _ : IsIso (p.app U ≫ j.appLE (p ⁻¹ᵁ U) ⊤ hjtop) := by
    rw [hSquare]
    infer_instance
  exact IsIso.of_isIso_comp_right (p.app U) (j.appLE (p ⁻¹ᵁ U) ⊤ hjtop)

end
end BiranII.NativeStructureAppCartesianOpen
