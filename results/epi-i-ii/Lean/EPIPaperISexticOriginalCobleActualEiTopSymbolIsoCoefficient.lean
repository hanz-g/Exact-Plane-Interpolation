import EPIActualNativeGlobalIsoAnyFrameScalar
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedSymbolGlobalSection
import EPIPaperISexticOriginalCobleDVRSecondEiTopWeightedHomOneScalar

/-! The actual top weighted symbol on the original E_i has a
single global scalar. Its coefficient in every specific chosen
native weighted chart is this scalar times the coefficient of one
specified global iso. Both original contact evaluations of the
global scalar are equal. Only the physical calibration of this iso
against the manuscript's radial/cubic frames is a separate step. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPI.ActualNativeHomGlobalIsoScalar EPI.ActualNativeAmbientHomCoefficientOverlap
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (d q t : ℕ) (r : C K v i d q t) := f K v i ⁻¹ᵁ r.chart.A.val
private abbrev A₀ (i : Fin 10) (t : ℕ) := originalCobleExtendingWeightedNativeSourceOnEi K v i t
private abbrev B₀ (i : Fin 10) (d q t k : ℕ) := originalCobleExtendingWeightedNativeTargetOnEi K v i d q t k

def originalCobleActualEiTopSymbolIsoCoefficient
    (i : Fin 10) (d q t k : ℕ) (e : A₀ K v i t ≅ B₀ K v i d q t k) (r : C K v i d q t) :
    Γ(E K i,W K v i d q t r) :=
  ambientNativeHomFrameCoefficient e.hom (W K v i d q t r)
    (originalCobleActualEiWeightedNativeSourceFrame K v i t r.chart r.sourceFrame)
    (originalCobleActualEiWeightedNativeTargetFrame K v i d q t k r.chart r.targetFrame)

theorem original_coble_actual_top_symbol_has_common_scalar_in_every_chosen_frame
    (i : Fin 10) (d q t k : ℕ) (hk : 2*k ≤ t) (e : A₀ K v i t ≅ B₀ K v i d q t k)
    (m : A K v t ⟶ B K v d q) {ι : Type u} (R : ι → C K v i d q t)
    (hCover : (⨆ j, W K v i d q t (R j)) = ⊤)
    (b : ∀ j, ℕ → Γ(Y K v,(R j).chart.A.val))
    (hb : ∀ j, originalCobleActualEiWeightedLocalCoefficient K v i d q t m (R j) -
      homogeneousWeightLift (R j).chart.radius (R j).chart.oldEquation t (b j) ∈
        weightIdeal (R j).chart.radius (R j).chart.oldEquation (t+1)) :
    ∃ c : Γ(E K i,⊤),
      (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i false)).hom c =
        (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i true)).hom c ∧
      ∀ j, originalCobleActualEiWeightedResidueRead K v i (R j).chart (b j k) =
        (E K i).presheaf.map (W K v i d q t (R j)).leTop.op c *
          originalCobleActualEiTopSymbolIsoCoefficient K v i d q t k e (R j) := by
  let H := nativeLinearHomModuleSheaf (A₀ K v i t) (B₀ K v i d q t k)
  obtain ⟨s,hs,_⟩ := original_coble_extending_weighted_symbol_global_section K v i d q t t k hk m R hCover b hb
  let m₀ := (nativeGlobalLinearHomSectionsEquiv (A₀ K v i t) (B₀ K v i d q t k)).symm s
  have hA : HasNativeCofinalFrames (A₀ K v i t) :=
    pullback_hasNativeCofinalFrames (f K v i) (A K v t)
      (originalCobleDVRSecondExtendingSource_hasNativeCofinalFrames K v t)
  obtain ⟨c,hc⟩ := exists_actual_native_Hom_scalar_for_all_local_coefficients
    (A₀ K v i t) (B₀ K v i d q t k) hA e m₀
  refine ⟨c,original_whole_old_Ei_regular_function_same_scalar_on_actual_Gamma_pair K i c,?_⟩
  intro j
  apply hc (W K v i d q t (R j))
    (originalCobleActualEiWeightedNativeSourceFrame K v i t (R j).chart (R j).sourceFrame)
    (originalCobleActualEiWeightedNativeTargetFrame K v i d q t k (R j).chart (R j).targetFrame)
  change H.presheaf.map (W K v i d q t (R j)).leTop.op
      ((nativeGlobalLinearHomSectionsEquiv (A₀ K v i t) (B₀ K v i d q t k)) m₀) =
      originalCobleActualEiWeightedLocalSymbolSection K v i d q t t k (R j) (b j)
  rw [show (nativeGlobalLinearHomSectionsEquiv (A₀ K v i t) (B₀ K v i d q t k)) m₀ = s from
    (nativeGlobalLinearHomSectionsEquiv (A₀ K v i t) (B₀ K v i d q t k)).apply_symm_apply s]
  exact hs j

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
