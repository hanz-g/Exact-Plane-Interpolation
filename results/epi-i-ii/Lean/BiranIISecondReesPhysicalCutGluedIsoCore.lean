import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Basic

/-! Turn the identical Cartier-chart corners into genuine pullbacks of the
canonical comparison, then detect its isomorphism on the target cover. -/
namespace BiranII.SecondReesPhysicalCutGluedIsoCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem physical_cut_comparison_chart_cartesian {P V H Z F : Scheme.{u}}
    {p : P ⟶ V} {j : V ⟶ F} {iH : P ⟶ H} {iZ : P ⟶ Z}
    {bH : H ⟶ F} {bZ : Z ⟶ F} {q : H ⟶ Z}
    (HH : IsPullback p iH j bH) (HZ : IsPullback p iZ j bZ)
    (hBase : q ≫ bZ = bH) (hChart : iH ≫ q = iZ) :
    IsPullback (𝟙 P) iH iZ q := by
  have hLeft : (𝟙 P) ≫ p = p := Category.id_comp p
  have hs : IsPullback ((𝟙 P) ≫ p) iH j (q ≫ bZ) := hLeft.symm ▸ hBase.symm ▸ HH
  have hw : (𝟙 P) ≫ iZ = iH ≫ q := (Category.id_comp iZ).trans hChart.symm
  exact hs.of_right hw HZ

theorem physical_cut_comparison_isIso_of_cover {H Z : Scheme.{u}} (q : H ⟶ Z)
    (Q : Scheme.OpenCover.{w} Z) (r : ∀ a, Q.X a ⟶ H)
    (hr : ∀ a, IsPullback (𝟙 (Q.X a)) (r a) (Q.f a) q) :
    IsIso q := by
  have ht : MorphismProperty.isomorphisms Scheme q :=
    (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) Q).mpr (by
      intro a
      let h := (hr a).flip
      let e : Q.X a ≅ pullback q (Q.f a) := h.isoPullback
      have he : e.hom ≫ Q.pullbackHom q a = 𝟙 (Q.X a) := h.isoPullback_hom_snd
      let _ : IsIso (e.hom ≫ Q.pullbackHom q a) :=
        he.symm ▸ (inferInstance : IsIso (𝟙 (Q.X a)))
      exact IsIso.of_isIso_comp_left e.hom (Q.pullbackHom q a))
  exact ht

end
end BiranII.SecondReesPhysicalCutGluedIsoCore
