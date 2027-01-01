import EPIPaperISexticOriginalCobleDVRSecondGenericFibre
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingModules

/-! The actual last −qW twist disappears on the literal generic open,
through the original ideal-times-module inclusion itself, not just an
abstract invertible module. -/
noncomputable section
namespace EPI.ActualNativeOffSupportProduct
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_restrict_product_inclusion_isIso_of_offSupport
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (M : Y.Modules)
    (V : Y.Opens) (hV : V ≤ I.support.compl) :
    IsIso ((restrictFunctor V.ι).map (inclusion I M)) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have hU : V.ι ''ᵁ U ≤ I.support.compl :=
    ((Scheme.Hom.image_mono V.ι (le_top : U ≤ ⊤)).trans_eq V.ι_image_top).trans hV
  exact inclusion_app_offSupport_bijective I M (V.ι ''ᵁ U) hU

end EPI.ActualNativeOffSupportProduct

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open EPI.SchemeActualIdealTimesModule EPI.ActualNativeOffSupportProduct
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev U := originalCobleDVRSecondGenericOpen K v
private abbrev τ := originalCobleDVRSecondGlobalParameter K v
private abbrev Iw := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker
private abbrev c := originalCobleDVRSecondCentralToGlobal K v

theorem original_coble_actual_generic_open_avoids_central_support :
    U K v ≤ (c K v).ker.support.compl := by
  intro x hx
  change x ∉ (c K v).ker.support
  intro hS
  obtain ⟨T,hTa,hxT,_⟩ := exists_isAffineOpen_mem_and_subset hx
  let V : (X K v).affineOpens := ⟨T,hTa⟩
  let r : Γ(X K v,V.val) := (X K v).presheaf.map V.val.leTop.op (τ K v)
  have hr : r ∈ (c K v).ker.ideal V := by
    rw [originalCobleDVRSecondCentral_affine_kernel_eq_span_parameter K v V]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hZ : x ∈ (X K v).zeroLocus (U := V.val) ((c K v).ker.ideal V) :=
    (mem_support_iff_of_mem (I := (c K v).ker) hxT).mp hS
  have hxR : x ∈ (X K v).basicOpen r := by
    change x ∈ (X K v).basicOpen ((X K v).presheaf.map V.val.leTop.op (τ K v))
    rw [Scheme.basicOpen_res]
    exact ⟨hxT,hx⟩
  exact ((Scheme.mem_zeroLocus_iff (X K v) _ x).mp hZ r hr) hxR

theorem original_coble_actual_generic_open_avoids_W_power_support (q : ℕ) :
    U K v ≤ ((Iw K v)^q).support.compl := by
  have hC : (c K v).ker ≤ Iw K v :=
    calc
      (c K v).ker ≤ (originalCobleDVRSecondGlobalWToCentral K v ≫ c K v).ker :=
        Scheme.Hom.le_ker_comp (originalCobleDVRSecondGlobalWToCentral K v) (c K v)
      _ = (originalCobleDVRSecondGlobalWToSecond K v).ker :=
        congrArg (fun f : OriginalCobleDVRSecondGlobalExceptionalOverGamma K v ⟶ X K v => f.ker)
          (originalCobleDVRSecondGlobalWToCentral_over_ambient K v)
      _ = Iw K v := originalCobleDVRSecondGlobalW_same_kernel K v
  have hW : (Iw K v).support ≤ (c K v).ker.support := support_antitone hC
  have hq : ((Iw K v)^q).support ≤ (Iw K v).support := by
    cases q with
    | zero => simp only [pow_zero,one_eq_top,support_top,bot_le]
    | succ q => rw [support_pow_succ]
  intro x hx
  change x ∉ ((Iw K v)^q).support
  intro hS
  exact (original_coble_actual_generic_open_avoids_central_support K v hx) (hW (hq hS))

theorem original_coble_actual_extending_target_generic_inclusion_isIso (d q : ℕ) :
    IsIso ((restrictFunctor (U K v).ι).map (originalCobleDVRSecondExtendingTargetInclusion K v d q)) :=
  actual_native_restrict_product_inclusion_isIso_of_offSupport ((Iw K v)^q)
    (originalCobleDVRSecondExtendingAmbient K v d q) (U K v)
    (original_coble_actual_generic_open_avoids_W_power_support K v q)

end EPIPaperISexticProj.E0AlgebraicSpecialization
