import BiranIINativeGroundFlatChartCover
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The smooth-dimension version of the actual Cartesian native marked
chart ground-cover argument already used for flatness. This is a
literal absolute-ground morphism property, not smoothness over a
degeneration parameter. -/
namespace EPI.ActualSmoothGroundCartesianMarkedCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_smooth_ground_restriction_of_cartesian_chart
    {T X Z S : Scheme.{u}} (n : ℕ) (b : Z ⟶ X) (q : X ⟶ S)
    (U : X.Opens) {p : T ⟶ U.toScheme} {j : T ⟶ Z}
    (H : IsPullback p j U.ι b) (hp : SmoothOfRelativeDimension n (p ≫ U.ι ≫ q)) :
    SmoothOfRelativeDimension n ((b ⁻¹ᵁ U).ι ≫ (b ≫ q)) := by
  let Hr := isPullback_morphismRestrict b U
  let e : T ≅ (b ⁻¹ᵁ U).toScheme := H.isoIsPullback _ _ Hr
  have he : e.hom ≫ (b ⁻¹ᵁ U).ι = j := H.isoIsPullback_hom_snd _ _ Hr
  have hEq : e.hom ≫ ((b ⁻¹ᵁ U).ι ≫ (b ≫ q)) = p ≫ U.ι ≫ q := by
    calc
      _ = (e.hom ≫ (b ⁻¹ᵁ U).ι) ≫ (b ≫ q) := (Category.assoc _ _ _).symm
      _ = j ≫ (b ≫ q) := congrArg (· ≫ (b ≫ q)) he
      _ = (j ≫ b) ≫ q := (Category.assoc _ _ _).symm
      _ = (p ≫ U.ι) ≫ q := congrArg (· ≫ q) H.w.symm
      _ = _ := Category.assoc _ _ _
  have hh : SmoothOfRelativeDimension n (e.hom ≫ ((b ⁻¹ᵁ U).ι ≫ (b ≫ q))) := hEq.symm ▸ hp
  have hRing : HasRingHomProperty (@SmoothOfRelativeDimension.{u} n)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) := inferInstance
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) hRing
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension.{u} n)
    (hP := hLocal.toRespects) e.hom ((b ⁻¹ᵁ U).ι ≫ (b ≫ q))).mp hh

theorem actual_smooth_ground_of_cartesian_marked_cover
    {X Z S : Scheme.{u}} {ν : Type w} {P : ν → Scheme.{u}}
    (n : ℕ) (b : Z ⟶ X) (q : X ⟶ S) (U : ν → X.Opens) (W : X.Opens)
    (hCover : W ⊔ (⨆ i, U i) = ⊤)
    (p : ∀ i, P i ⟶ (U i).toScheme) (j : ∀ i, P i ⟶ Z) (off : W.toScheme ⟶ Z)
    (H : ∀ i, IsPullback (p i) (j i) (U i).ι b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
    (hProp : ∀ i, SmoothOfRelativeDimension n (p i ≫ (U i).ι ≫ q)) (hOff : SmoothOfRelativeDimension n (W.ι ≫ q)) :
    SmoothOfRelativeDimension n (b ≫ q) := by
  let op : Option ν → Z.Opens := fun i => match i with | none => b ⁻¹ᵁ W | some a => b ⁻¹ᵁ U a
  have hSup : (⨆ i, op i) = (b ⁻¹ᵁ W) ⊔ (⨆ a, b ⁻¹ᵁ U a) := by
    apply le_antisymm
    · apply iSup_le
      intro a
      cases a with
      | none => exact le_sup_left
      | some a => exact (le_iSup (fun a => b ⁻¹ᵁ U a) a).trans le_sup_right
    · apply sup_le
      · exact le_iSup op none
      · apply iSup_le
        intro a
        exact le_iSup op (some a)
  have hTop : (⨆ i, op i) = ⊤ := by
    rw [hSup,← Scheme.Hom.preimage_iSup,← Scheme.Hom.preimage_sup,hCover,Scheme.Hom.preimage_top]
  have hRing : HasRingHomProperty (@SmoothOfRelativeDimension.{u} n)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) := inferInstance
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) hRing
  apply @IsZariskiLocalAtSource.of_iSup_eq_top (@SmoothOfRelativeDimension.{u} n)
    hLocal _ _ _ _ op hTop
  intro i
  cases i with
  | none =>
    exact actual_smooth_ground_restriction_of_cartesian_chart n b q W Hoff (by simpa only [Category.id_comp] using hOff)
  | some a =>
    exact actual_smooth_ground_restriction_of_cartesian_chart n b q (U a) (H a) (hProp a)

end
end EPI.ActualSmoothGroundCartesianMarkedCover
