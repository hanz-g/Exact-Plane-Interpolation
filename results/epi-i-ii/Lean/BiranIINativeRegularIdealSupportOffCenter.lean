import BiranIIRegularPrincipalIdealOpenCover
import BiranIISecondReesPhysicalCutCoverCore

namespace BiranII.NativeRegularIdealSupportOffCenter
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open EPI.ActualNativeRegularIdealPullback
open BiranII.NativeExceptionalRegularPrincipalAtlas
open BiranII.RegularPrincipalIdealOpenCover BiranII.SecondReesPhysicalCutCoverCore
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Pulling a Cartier ideal back through a blowup is regular if the exact
support lies inside its genuine identity chart. This does not require the
blowup projection to be flat globally. -/
theorem actual_regular_principal_pullback_support_on_identity
    {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (hJ : RegularPrincipalAroundEveryPoint J)
    (W : Y.Opens) (off : W.toScheme ⟶ X)
    (H : IsPullback (𝟙 W.toScheme) off W.ι f)
    (hW : (J.support : Set ↥Y) ⊆ W) :
    RegularPrincipalAroundEveryPoint (J.comap f) := by
  classical
  let D := J.comap f
  let _ : IsOpenImmersion off :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) H (inferInstanceAs (IsOpenImmersion W.ι))
  have hProj : off ≫ f = W.ι := H.w.symm.trans (Category.id_comp _)
  have hD : D.comap off = J.comap W.ι := by
    change (J.comap f).comap off = _
    rw [← Scheme.IdealSheafData.comap_comp,hProj]
  have hR : RegularPrincipalAroundEveryPoint (D.comap off) := by
    rw [hD]
    exact regular_principal_ideal_of_flat_pullback W.ι J hJ
  have hRange : Set.range off = (f ⁻¹ᵁ W : Set ↥X) := by
    change Set.range off = f ⁻¹' (W : Set ↥Y)
    simpa only [W.range_ι] using physical_cut_chart_range H.flip
  intro x
  by_cases hx : x ∈ D.support
  · have hfx : f x ∈ J.support := by
      rw [show D = J.comap f from rfl, Scheme.IdealSheafData.support_comap] at hx
      exact hx
    have hxW : x ∈ f ⁻¹ᵁ W := hW hfx
    have hxR : x ∈ Set.range off := hRange.symm ▸ hxW
    obtain ⟨z,rfl⟩ := hxR
    obtain ⟨V,hV,c,hc,hcD⟩ := hR z
    exact regular_principal_around_image_of_open_immersion off D V z hV c hc hcD
  · have hxc : x ∈ D.support.compl := hx
    obtain ⟨U,hUa,hxU,hUD⟩ := exists_isAffineOpen_mem_and_subset hxc
    let V : X.affineOpens := ⟨U,hUa⟩
    have h1 : (1 : Γ(X,V.val)) ∈ D.sections V.val :=
      (D.one_mem_sections_iff_le_support_compl V.val).2 hUD
    rw [D.sections_eq_ideal V] at h1
    have htop : D.ideal V = ⊤ := (Ideal.eq_top_iff_one (D.ideal V)).mpr h1
    exact ⟨V,hxU,1,isRegular_one,htop.trans Ideal.span_singleton_one.symm⟩
end
end BiranII.NativeRegularIdealSupportOffCenter
