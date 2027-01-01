import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Restrict

/-! Cover the actual closed scheme by its actual marked and complement
charts, using the true underlying pullback ranges. -/
namespace BiranII.SecondReesPhysicalCutCoverCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem physical_cut_chart_range {T V F X : Scheme.{u}}
    {j : T ⟶ F} {q : T ⟶ V} {f : F ⟶ X} {v : V ⟶ X}
    (H : IsPullback j q f v) :
    Set.range j = f ⁻¹' Set.range v := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    (Scheme.image_preimage_eq_of_isPullback H.flip (Set.univ : Set ↥V))

variable {F Z : Scheme.{u}} {ν : Type w}
variable (b : Z ⟶ F) (U : ν → F.Opens) (W : F.Opens)
variable (hCover : W ⊔ (⨆ a, U a) = ⊤)
variable {A P : ν → Scheme.{u}}
variable (j : ∀ a, A a ⟶ F) (proj : ∀ a, P a ⟶ A a)
variable (ℓ : ∀ a, P a ⟶ Z) (off : W.toScheme ⟶ Z)
variable (hRange : ∀ a, Set.range (j a) = (U a : Set ↥F))
variable (H : ∀ a, IsPullback (proj a) (ℓ a) (j a) b)
variable (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
variable (hOpen : ∀ a, IsOpenImmersion (ℓ a)) (hOff : IsOpenImmersion off)

def actual_rees_physical_cut_open_cover : Z.OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Option ν)
    (fun a => match a with | none => W.toScheme | some i => P i)
    (fun a => match a with | none => off | some i => ℓ i)
    (by
      intro z
      have h : b z ∈ W ⊔ (⨆ a, U a) :=
        hCover.ge (show b z ∈ (⊤ : F.Opens) from trivial)
      rcases TopologicalSpace.Opens.mem_sup.mp h with hz | hz
      · have hOffRange : Set.range off = b ⁻¹' (W : Set ↥F) := by
          rw [physical_cut_chart_range Hoff.flip]
          exact congrArg (fun T : Set ↥F => b ⁻¹' T) W.range_ι
        have hzRange : z ∈ Set.range off :=
          (congrArg (fun T : Set ↥Z => z ∈ T) hOffRange).mpr hz
        obtain ⟨x, hx⟩ := hzRange
        exact ⟨none, x, hx⟩
      · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
        have hMarkedRange : Set.range (ℓ i) = b ⁻¹' (U i : Set ↥F) := by
          rw [physical_cut_chart_range (H i).flip, hRange i]
        have hzRange : z ∈ Set.range (ℓ i) :=
          (congrArg (fun T : Set ↥Z => z ∈ T) hMarkedRange).mpr hi
        obtain ⟨x, hx⟩ := hzRange
        exact ⟨some i, x, hx⟩)
    (fun a => match a with | none => hOff | some i => hOpen i)

end
end BiranII.SecondReesPhysicalCutCoverCore
