import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedProductIso
import EPIPaperISexticOriginalCobleDVRGenericProjectiveMarkedProduct
import EPIActualNativeIdealTimesModuleNamedTensorIso
import BiranIINativeWeightedBlowupHZero

/-! Native H0 of the true original marked generic plane product is the
kernel of the actual weighted tuple on the ten original generic
closed marks. This is the same genuine fractional coefficient field
and original grading. The exact direct-image iso is the one separate
geometric input to be discharged by the actual ten selected Rees charts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open BiranII.NativeWeightedLineKernel BiranII.NativeWeightedBlowupHZero
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev X := OriginalCobleDVRFirstGenericBlowup K v
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev g := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 3) (L K)
private abbrev H (m : ℕ) := (originalCobleDVRFirstGenericExceptionalIdeal K v)^m
private abbrev D (m : ℕ) := (originalCobleDVRGenericProjectiveCenter K v)^m
private abbrev J (i : Fin 10) := (originalCobleDVRGenericProjectiveMark K v i).ker
private abbrev Q (d : ℕ) := Proj.twistingSheaf (G K) (d : ℤ)

abbrev originalCobleDVRGenericPlaneGroundArrow : P K ⟶ Spec (CommRingCat.of (L K)) :=
  Proj.toSpecCoeff (R := L K) (G K)

abbrev originalCobleDVRFirstGenericGroundArrow : X K v ⟶ Spec (CommRingCat.of (L K)) :=
  g K v ≫ originalCobleDVRGenericPlaneGroundArrow K

abbrev originalCobleDVRGenericPlaneGroundOver : (P K).Over (Spec (CommRingCat.of (L K))) :=
  ⟨originalCobleDVRGenericPlaneGroundArrow K⟩
abbrev originalCobleDVRFirstGenericGroundOver : (X K v).Over (Spec (CommRingCat.of (L K))) :=
  ⟨originalCobleDVRFirstGenericGroundArrow K v⟩
attribute [local instance] originalCobleDVRGenericPlaneGroundOver originalCobleDVRFirstGenericGroundOver

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_actual_generic_plane_twist_has_frames (d : ℕ) :
    HasNativeCofinalFrames (Q K d) := by
  let a : Fin 3 → MvPolynomial (Fin 3) (L K) := MvPolynomial.X
  have ha (i : Fin 3) : a i ∈ G K 1 := MvPolynomial.X_mem_homogeneousSubmodule i
  have hC : (⨆ i, Proj.basicOpen (G K) (a i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (G K) a (MvPolynomial.irrelevant_eq_span_X (Fin 3) (L K)).le
  exact proj_hasNativeCofinalFrames a ha hC (d : ℤ)

theorem original_coble_actual_generic_marked_product_hZero_of_direct_image
    (d m : ℕ) (eH : (pushforward (g K v)).obj (H K v m).sheaf ≅ (D K v m).sheaf) :
    Nonempty (Γ(originalCobleDVRFirstGenericMarkedPlaneTwist K v d m,⊤) ≃ₗ[L K]
      LinearMap.ker (nativeGroundWeightedTupleEval (L K) (Finset.univ : Finset (Fin 10))
        (J K v) (fun _ => m) (Q K d))) := by
  let _ : (g K v).IsOver (Spec (CommRingCat.of (L K))) := ⟨rfl⟩
  let M := originalCobleDVRFirstGenericMarkedPlaneTwist K v d m
  let T := (pullback (g K v)).obj (Q K d)
  have hQ := original_Coble_actual_generic_plane_twist_has_frames K d
  have hT : HasNativeCofinalFrames T := pullback_hasNativeCofinalFrames (g K v) _ hQ
  let eL : M ≅ siteTensor T (H K v m).sheaf :=
    (actualNativeIdealTimesModuleNamedTensorIso (H K v m) T hT).symm ≪≫
      TauCeti.SheafOfModules.tensorProductComm (X K v).sheaf (H K v m).sheaf T
  exact actual_native_weighted_blowup_hZero (L K) (g K v) (Q K d) hQ (H K v m) (D K v m)
    M eL eH Finset.univ (J K v) (fun _ => m)
    (originalCobleDVRGenericProjectiveCenter_pow_eq_product K v m)
    (originalCobleDVRGenericProjectiveMarks_pairwise_disjoint_support K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
