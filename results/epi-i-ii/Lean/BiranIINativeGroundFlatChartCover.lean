import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Restrict

/-! Ground flatness on actual Cartesian Rees chart covers, and recovery of
flatness over the same étale base from flatness over its parameter line.
No change of the original base or its chosen residue point. -/
namespace BiranII.NativeGroundFlatChartCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_flat_of_comp_etale
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale g]
    (h : Flat (f ≫ g)) : Flat f := by
  let j : X ⟶ pullback (f ≫ g) g := pullback.lift (𝟙 X) f (Category.id_comp _)
  have h₁ : j ≫ pullback.fst (f ≫ g) g = 𝟙 X := by
    simp only [j,pullback.lift_fst]
  have h₂ : j ≫ pullback.snd (f ≫ g) g = f := by
    simp only [j,pullback.lift_snd]
  let _ : Etale (pullback.fst (f ≫ g) g) := inferInstance
  let _ : Etale (j ≫ pullback.fst (f ≫ g) g) := by
    rw [h₁]
    infer_instance
  let _ : Etale j := Etale.of_comp j (pullback.fst (f ≫ g) g)
  let _ : Flat j := Etale.iff_flat_and_formallyUnramified.mp (inferInstance : Etale j) |>.1
  let _ : Flat (f ≫ g) := h
  have H : Flat (j ≫ pullback.snd (f ≫ g) g) := inferInstance
  exact h₂ ▸ H

theorem actual_flat_ground_restriction_of_cartesian_chart
    {T X Z S : Scheme.{u}} (b : Z ⟶ X) (q : X ⟶ S)
    (U : X.Opens) {p : T ⟶ U.toScheme} {j : T ⟶ Z}
    (H : IsPullback p j U.ι b) (hp : Flat (p ≫ U.ι ≫ q)) :
    Flat ((b ⁻¹ᵁ U).ι ≫ (b ≫ q)) := by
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
  have hh : Flat (e.hom ≫ ((b ⁻¹ᵁ U).ι ≫ (b ≫ q))) := hEq.symm ▸ hp
  let _ : Flat (e.hom ≫ ((b ⁻¹ᵁ U).ι ≫ (b ≫ q))) := hh
  let _ : Flat e.inv := inferInstance
  have hcomp : Flat (e.inv ≫ (e.hom ≫ ((b ⁻¹ᵁ U).ι ≫ (b ≫ q)))) :=
    Flat.comp e.inv (e.hom ≫ ((b ⁻¹ᵁ U).ι ≫ (b ≫ q)))
  simpa only [← Category.assoc,e.inv_hom_id,Category.id_comp] using hcomp

theorem actual_flat_ground_of_cartesian_marked_cover
    {X Z S : Scheme.{u}} {ν : Type w} {P : ν → Scheme.{u}}
    (b : Z ⟶ X) (q : X ⟶ S) (U : ν → X.Opens) (W : X.Opens)
    (hCover : W ⊔ (⨆ i, U i) = ⊤)
    (p : ∀ i, P i ⟶ (U i).toScheme) (j : ∀ i, P i ⟶ Z) (off : W.toScheme ⟶ Z)
    (H : ∀ i, IsPullback (p i) (j i) (U i).ι b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
    (hProp : ∀ i, Flat (p i ≫ (U i).ι ≫ q)) (hOff : Flat (W.ι ≫ q)) :
    Flat (b ≫ q) := by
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
  let _ : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Flat) (f := b ≫ q) op hTop).mpr
  intro i
  cases i with
  | none =>
    exact actual_flat_ground_restriction_of_cartesian_chart b q W Hoff (by simpa only [Category.id_comp] using hOff)
  | some a =>
    exact actual_flat_ground_restriction_of_cartesian_chart b q (U a) (H a) (hProp a)

end
end BiranII.NativeGroundFlatChartCover
