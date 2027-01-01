import EPIPaperISexticOriginalCobleActualEiCalibratedWeightedTargetAllFrames
import EPIActualNativeCalibratedHomOneGlobalScalar

/-! One global scalar for the top weighted symbol on the actual
original E_i after exact physical source/target/normal calibration.
This is independent of local choice of chart or raw coefficient.
At each real ordered contact, raw residue times s*n^k reads the
same global function on this same E_i. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeRegularIdealPullback EPI.ActualSiteTensorSection
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualNativeHomGlobalIsoScalar
open Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev W (i : Fin 10) (r : C K v i) := f K v i ⁻¹ᵁ r.A.val
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev M (i : Fin 10) (d q : ℕ) : (E K i).Modules := (pullback (f K v i)).obj (B K v d q)
private abbrev N (i : Fin 10) (k : ℕ) : (E K i).Modules := (pullback (f K v i)).obj ((V K v)^k).sheaf
private abbrev R (i : Fin 10) (l : ℕ) : (E K i).Modules := (pullback (f K v i)).obj ((J K v)^l).sheaf
private abbrev T (i : Fin 10) (d q t k : ℕ) := originalCobleExtendingWeightedNativeTargetOnEi K v i d q t k
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev radiusFrame (i : Fin 10) (r : C K v i) (n : ℕ) :=
  pullbackOpenFrame (f K v i) r.A.val ((J K v)^n).sheaf (originalCobleActualEiRadiusPowerFrame K v i r n)

private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev S (i : Fin 10) (t : ℕ) := originalCobleExtendingWeightedNativeSourceOnEi K v i t
private abbrev H (i : Fin 10) (d q t k : ℕ) := nativeLinearHomModuleSheaf (S K v i t) (T K v i d q t k)
private abbrev sourceFrame (i : Fin 10) (t : ℕ) (r : C K v i)
    (a : O r.A.val.toScheme ≅ (AS K v t).restrict r.A.val.ι) :=
  originalCobleActualEiWeightedNativeSourceFrame K v i t r a
private abbrev targetFrame (i : Fin 10) (d q t k : ℕ) (r : C K v i)
    (b : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι) :=
  originalCobleActualEiWeightedNativeTargetFrame K v i d q t k r b

theorem original_coble_actual_Ei_calibrated_weighted_symbol_global_scalar
    (i : Fin 10) (d q t k : ℕ) (hk : 2*k≤t)
    (eA : S K v i t≅R K v i t) (eB : M K v i d q≅O (E K i))
    (eN : (pullback (f K v i)).obj (V K v).sheaf ≅ R K v i 2)
    (σ : Γ(H K v i d q t k,⊤)) :
    ∃ c : Γ(E K i,⊤), ∀ (r : C K v i)
      (a : O r.A.val.toScheme ≅ (AS K v t).restrict r.A.val.ι)
      (b : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι)
      (ρ s n : Γ(E K i,W K v i r)),
      eA.hom.app (W K v i r) (ambientCompatibleFrameSection (S K v i t) (W K v i r)
        (sourceFrame K v i t r a))=ambientCompatibleFrameSection (R K v i t)
          (W K v i r) (radiusFrame K v i r t) →
      eB.hom.app (W K v i r) (ambientCompatibleFrameSection (M K v i d q) (W K v i r)
        (pullbackOpenFrame (f K v i) r.A.val (B K v d q) b))=s →
      eN.hom.app (W K v i r)
        (ambientCompatibleFrameSection ((pullback (f K v i)).obj (V K v).sheaf) (W K v i r)
          (pullbackOpenFrame (f K v i) r.A.val (V K v).sheaf
            (generatorOpenIso (V K v) r.A r.oldEquation r.old_regular.left r.old_ideal r.A.val le_rfl))) =
        n • ambientCompatibleFrameSection (R K v i 2) (W K v i r) (radiusFrame K v i r 2) →
      (H K v i d q t k).presheaf.map (W K v i r).leTop.op σ =
        ρ • nativeLinearHomFrameSection (S K v i t) (T K v i d q t k) (W K v i r)
          (sourceFrame K v i t r a) (targetFrame K v i d q t k r b) →
      ρ*(s*n^k)=(E K i).presheaf.map (W K v i r).leTop.op c := by
  obtain ⟨eT,hT⟩ := original_coble_actual_Ei_calibrated_weighted_target_all_frames K v i d q t k hk eB eN
  let S₀ := S K v i t
  let T₀ := T K v i d q t k
  let m := (nativeGlobalLinearHomSectionsEquiv S₀ T₀).symm σ
  have hs : nativeGlobalLinearHomSectionsEquiv S₀ T₀ m=σ :=
    (nativeGlobalLinearHomSectionsEquiv S₀ T₀).apply_symm_apply σ
  have hA : HasNativeCofinalFrames S₀ :=
    pullback_hasNativeCofinalFrames (f K v i) (AS K v t)
      (originalCobleDVRSecondExtendingSource_hasNativeCofinalFrames K v t)
  obtain ⟨c,hc⟩ := exists_actual_native_calibrated_Hom_one_global_scalar S₀ T₀ (R K v i t) hA eA eT m
  refine ⟨c,?_⟩
  intro r a b ρ s n ha hb hn hσ
  let U := W K v i r
  let a₀ := sourceFrame K v i t r a
  let b₀ := targetFrame K v i d q t k r b
  have hσ' : (H K v i d q t k).presheaf.map U.leTop.op
      (nativeGlobalLinearHomSectionsEquiv S₀ T₀ m) =
        ρ • nativeLinearHomFrameSection S₀ T₀ U a₀ b₀ :=
    (congrArg ((H K v i d q t k).presheaf.map U.leTop.op).hom hs).trans hσ
  exact hc U a₀ b₀ (radiusFrame K v i r t) ρ (s*n^k) ha (hT r b s n hb hn) hσ'
end EPIPaperISexticProj.E0AlgebraicSpecialization
