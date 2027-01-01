import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeLinePowerComparison
import EPIPaperISexticOriginalCobleWholeOldExceptionalExactGammaPairScalar
import EPIActualNativeHomGlobalIsoScalar

/-! At actual weight t the degree-zero native Hom of the true E_i admits one global scalar
normalization, simultaneously on both real contacts. The chosen iso is common to all sections
and comes from the same actual cubic input. This does not assert the equality of this iso with
the manuscript's literal radial/Euler frames. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualNativeHomGlobalIsoScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (i : Fin 10) (t : ℕ) := originalCobleExtendingWeightedNativeSourceOnEi K v i t
private abbrev B (i : Fin 10) (d q t k : ℕ) := originalCobleExtendingWeightedNativeTargetOnEi K v i d q t k
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i

theorem original_coble_actual_top_weight_coefficient_Hom_one_scalar_on_both_contacts
    (i : Fin 10) (d q varpi t k : ℕ) (hd : d = varpi+6*q) (hk : 2*k ≤ t)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf) :
    ∃ e : A K v i t ≅ B K v i d q t k,
      ∀ m : A K v i t ⟶ B K v i d q t k,
        ∃ c : Γ(E K i,⊤),
          (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i false)).hom c =
            (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i true)).hom c ∧
          ∀ (U : (E K i).Opens) (a : O U.toScheme ≅ (A K v i t).restrict U.ι),
            (nativeLinearHomModuleSheaf (A K v i t) (B K v i d q t k)).presheaf.map U.leTop.op
              (nativeGlobalLinearHomSectionsEquiv (A K v i t) (B K v i d q t k) m) =
              (E K i).presheaf.map U.leTop.op c •
                nativeLinearHomFrameSection (A K v i t) (B K v i d q t k) U a
                  (a ≪≫ (restrictFunctor U.ι).mapIso e) := by
  obtain ⟨ea⟩ := original_coble_actual_Ei_weighted_native_source_old_power K v i t
  obtain ⟨eb⟩ := original_coble_actual_Ei_weighted_native_target_old_power K v i d q varpi t k hd hk eZ
  let e : A K v i t ≅ B K v i d q t k := ea ≪≫ eb.symm
  have hA : HasNativeCofinalFrames (A K v i t) :=
    pullback_hasNativeCofinalFrames (originalCobleActualEiToSecond K v i)
      (originalCobleDVRSecondExtendingSource K v t)
      (originalCobleDVRSecondExtendingSource_hasNativeCofinalFrames K v t)
  refine ⟨e,fun m => ?_⟩
  obtain ⟨c,hc⟩ := exists_actual_native_Hom_scalar_in_all_aligned_frames _ _ hA e m
  exact ⟨c,original_whole_old_Ei_regular_function_same_scalar_on_actual_Gamma_pair K i c,hc⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
