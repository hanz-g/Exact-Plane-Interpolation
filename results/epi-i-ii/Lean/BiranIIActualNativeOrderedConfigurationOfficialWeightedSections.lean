import BiranIINativeOrderedCartesianMarkedSections
import BiranIINativeOfficialOrdinaryMarkedWeightedSections
import EPIThickeningCentralDivisor
import EPIActualNativeFrameTransport

/-! Direct original ordered-configuration comparison with the literal
official blowup, rather than the generated strict Rees surface.
Each actual field-valued configuration determines its same marked
closed sections via the given Cartesian base change. The genuine
official ordinary weighted line has exactly the same native global
sections as the original ideal-tensored line on the base-changed
surface, with the original labelled weights. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeOrderedCartesianMarkedSections
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ordered_configuration_official_weighted_sections
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of F))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of F)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    {ι : Type u} [Fintype ι]
    (t : Spec (.of F) ⟶ orderedPower (X ↘ Spec (.of k)) (Fintype.card ι))
    (ht : t ≫ orderedGround (X ↘ Spec (.of k)) (Fintype.card ι) =
      Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (x : Spec (.of F))
    (hd : t x ∈ orderedDistinctOpen (X ↘ Spec (.of k)) (Fintype.card ι))
    (w : ι → ℕ) (D : InvertibleSheaf X) :
    let m (a : ι) := configurationMark g H t ht a
    let Q := (Scheme.Modules.pullback g).obj D.obj
    let K : Y.IdealSheafData := ∏ a : ι, (m a).ker ^ w a
    let J : Y.IdealSheafData := ⨅ a : ι, (m a).ker
    let β := J.blowupToBase
    let _ : J.blowup.Over (Spec (.of F)) := ⟨β ≫ (Y ↘ Spec (.of F))⟩
    let L := siteTensor ((Scheme.Modules.pullback β).obj Q) (K.comap β).sheaf
    let Lbase := siteTensor Q K.sheaf
    Nonempty (Γ(L,⊤) ≃ₗ[F] Γ(Lbase,⊤)) ∧
      Module.finrank F Γ(L,⊤) = Module.finrank F Γ(Lbase,⊤) ∧
      (Module.Finite F Γ(Lbase,⊤) → Module.Finite F Γ(L,⊤)) := by
  classical
  intro m Q K J β overZ L Lbase
  let _ : J.blowup.Over (Spec (.of F)) := overZ
  let _ : IsProper (Y ↘ Spec (.of F)) :=
    MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of F)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 2) H inferInstance
  have hMarks := actual_ordered_configuration_marks (I := ι) g H t ht x hd
  have hDisjoint := hMarks.2.2.2
  have hDistinct : Function.Injective (fun i : ι => m i (⊥ : PrimeSpectrum F)) := by
    intro i j hij
    by_contra hne
    have hi : m i (⊥ : PrimeSpectrum F) ∈ (((m i).ker).support : Set ↥Y) := by
      rw [Scheme.Hom.support_ker]
      exact subset_closure (Set.mem_range_self _)
    have hj : m j (⊥ : PrimeSpectrum F) ∈ (((m j).ker).support : Set ↥Y) := by
      rw [Scheme.Hom.support_ker]
      exact subset_closure (Set.mem_range_self _)
    have hEq : m i (⊥ : PrimeSpectrum F) = m j (⊥ : PrimeSpectrum F) := hij
    have hj' : m i (⊥ : PrimeSpectrum F) ∈ (((m j).ker).support : Set ↥Y) :=
      Eq.mpr (congrArg (fun z : ↥Y => z ∈ (((m j).ker).support : Set ↥Y)) hEq) hj
    exact Set.disjoint_left.mp (hDisjoint hne) hi hj'
  have hQ : HasNativeCofinalFrames Q :=
    pullback_hasNativeCofinalFrames g D.obj (EPI.ExtRow.Thickening.frames_line D)
  exact actual_native_official_ordinary_marked_weighted_sections_all
    (Y ↘ Spec (.of F)) m hMarks.2.1 hDistinct Q hQ w

end
end BiranII.JointOrdinary
