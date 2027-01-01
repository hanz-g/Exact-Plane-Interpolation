import BiranIISelectedNativeReesArmIntegral
import BiranIISecondReesPhysicalCutCoverCore
import EPIActualOpenCoverIntegral

/-! The nonempty true off-center piece of the selected integral labelled plane
meets each nonempty actual marked Rees piece. The actual selected vertical
component is integral, using its original cover rather than an abstract model. -/
namespace BiranII.SelectedNativeVerticalIntegralCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

open BiranII.SelectedNativeReesArmIntegral
open BiranII.SecondReesPhysicalCutCoverCore
open EPI.ActualOpenCoverIntegral

theorem actual_selected_vertical_is_integral_by_its_native_rees_cover
    {X Y : Scheme.{u}} [IsIntegral Y] {ν : Type w}
    (b : X ⟶ Y) (D : Y.IdealSheafData)
    (U : ν → Y.Opens) (W : Y.Opens) (hW : W = D.support.compl)
    (hNoEmpty : Nonempty ↥W.toScheme) (hCover : W ⊔ (⨆ i, U i) = ⊤)
    (B : ν → CommRingCat.{u}) (J : ∀ i, Ideal (B i))
    (j : ∀ i, Spec (B i) ⟶ Y) (hjOpen : ∀ i, IsOpenImmersion (j i))
    (hj : ∀ i, Set.range (j i) = (U i : Set ↥Y))
    (l : ∀ i, Proj (grade (J i)) ⟶ X) (off : W.toScheme ⟶ X)
    (H : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (j i) b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
    (hI : ∀ i, D.comap (j i) = ofIdealTop ((J i).map (Scheme.ΓSpecIso (B i)).inv.hom)) :
    IsIntegral X := by
  let P (i : ν) : Scheme.{u} := Proj (grade (J i))
  let proj (i : ν) : P i ⟶ Spec (B i) := Proj.toSpecCoeff (grade (J i))
  have hOpen (i : ν) : IsOpenImmersion (l i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (H i) (hjOpen i)
  have hWi : IsOpenImmersion W.ι := inferInstance
  have hOff : IsOpenImmersion off :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hoff hWi
  let V := actual_rees_physical_cut_open_cover b U W hCover j proj l off hj H Hoff hOpen hOff
  have hWne : (D.support.compl : Set ↥Y).Nonempty := by
    rw [← hW]
    obtain ⟨x⟩ := hNoEmpty
    have hr : W.ι x ∈ Set.range W.ι := ⟨x, rfl⟩
    rw [W.range_ι] at hr
    exact ⟨W.ι x, hr⟩
  have hArm (i : ν) (hi : Nonempty ↥(P i)) : IsIntegral (P i) ∧
      ∃ z : P i, b (l i z) ∈ D.support.compl := by
    let _ : IsOpenImmersion (j i) := hjOpen i
    have heq : l i ≫ b = (Iso.refl (P i)).hom ≫ proj i ≫ j i := by
      simpa only [Iso.refl_hom, Category.id_comp] using (H i).w.symm
    exact actual_native_rees_arm_integral_and_meets_off_center b D hWne (J i)
      (j i) (l i) (Iso.refl (P i)) heq (hI i) hi
  have hRef : Nonempty ↥(V.X none) := hNoEmpty
  have hrOff : Set.range off = b ⁻¹' (W : Set ↥Y) := by
    rw [physical_cut_chart_range Hoff.flip, W.range_ι]
  refine integral_of_reference_open_cover V ?_ none hRef ?_
  · intro i hi
    change Option ν at i
    cases i with
    | none =>
      change IsIntegral W.toScheme
      exact @isIntegral_of_isOpenImmersion W.toScheme Y W.ι hWi inferInstance hNoEmpty
    | some j' =>
      exact (hArm j' hi).1
  · intro i hi
    change Option ν at i
    let _ : IsOpenImmersion off := hOff
    cases i with
    | none =>
      change ∃ z : W.toScheme, off z ∈ off.opensRange
      obtain ⟨z⟩ := hNoEmpty
      exact ⟨z, Scheme.Hom.mem_opensRange.mpr ⟨z, rfl⟩⟩
    | some j' =>
      change ∃ z : P j', l j' z ∈ off.opensRange
      obtain ⟨z,hz⟩ := (hArm j' hi).2
      have hzr : l j' z ∈ Set.range off := by
        rw [hrOff]
        change b (l j' z) ∈ W
        rw [hW]
        exact hz
      exact ⟨z, Scheme.Hom.mem_opensRange.mpr hzr⟩

end
end BiranII.SelectedNativeVerticalIntegralCover
