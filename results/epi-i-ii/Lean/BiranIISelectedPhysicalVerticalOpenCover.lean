import BiranIISecondReesPhysicalCutCube
import BiranIISecondReesPhysicalCutCoverCore

/-! A chosen scalar pullback preserves the original off-center identity and
the actual chosen cover by marked and off-center Rees arms. -/
namespace BiranII.SelectedPhysicalVerticalOpenCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

open BiranII.SecondReesPhysicalCutCube BiranII.SecondReesPhysicalCutCoverCore

theorem actual_selected_vertical_off_arm
    {X Y X' Y' : Scheme.{u}} (b : X ⟶ Y) (b' : X' ⟶ Y')
    (x : X' ⟶ X) (y : Y' ⟶ Y) (H : IsPullback x b' b y)
    (W : Y.Opens) (off : W.toScheme ⟶ X)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b) :
    let W' := y ⁻¹ᵁ W
    ∃ off' : W'.toScheme ⟶ X',
      IsPullback (y ∣_ W) off' off x ∧
      IsPullback (𝟙 W'.toScheme) off' W'.ι b' ∧ IsOpenImmersion off' := by
  intro W'
  let r : W'.toScheme ⟶ W.toScheme := y ∣_ W
  have HU : IsPullback W'.ι r y W.ι := (isPullback_morphismRestrict y W).flip
  have HL : IsPullback r (𝟙 W'.toScheme) (𝟙 W.toScheme) r := IsPullback.of_id_snd
  obtain ⟨off', _, _, Ho, Hb⟩ :=
    physical_cut_chart_cube r (𝟙 W'.toScheme) (𝟙 W.toScheme) r off W.ι b
      W'.ι y x b' HL Hoff HU H
  exact ⟨off',Ho,Hb,MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hb
    (inferInstance : IsOpenImmersion W'.ι)⟩

theorem actual_selected_vertical_base_cover
    {Y Y' : Scheme.{u}} {ν : Type w} (y : Y' ⟶ Y)
    (W : Y.Opens) (U : ν → Y.Opens) (hCover : W ⊔ (⨆ a, U a) = ⊤) :
    (y ⁻¹ᵁ W) ⊔ (⨆ a, y ⁻¹ᵁ U a) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, ← Scheme.Hom.preimage_sup, hCover, Scheme.Hom.preimage_top]

theorem actual_selected_vertical_marked_open_range
    {A A' Y Y' : Scheme.{u}} (y : Y' ⟶ Y)
    (U : Y.Opens) (inc : A ⟶ Y) (hinc : Set.range inc = (U : Set ↥Y))
    (inc' : A' ⟶ Y') (q : A' ⟶ A) (H : IsPullback q inc' inc y) :
    Set.range inc' = (y ⁻¹ᵁ U : Set ↥Y') := by
  exact (physical_cut_chart_range H.flip).trans
    (congrArg (fun A : Set ↥Y => y ⁻¹' A) hinc)

end
end BiranII.SelectedPhysicalVerticalOpenCover
