import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchNativeFrame
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaNativeAxisCoordinate

/-! For every true paired original Gamma patch, the actual shear
coefficient delta of the original moving Euler rows is the square
of the same pulled binary coordinate on its axis. Both chosen
Gamma_A and off-A physical row ancestries are retained. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : A₀ K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : A₀ K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : A₀ K) (r : Q K A) (s : P K A r)
private abbrev C (b : Bool) := OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s b
private abbrev V {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchAffine K A r s S
private abbrev W {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchOpen K A r s S
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev R (U : (Y K).affineOpens) := Γ(Y K,U.val)
private abbrev D (U : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) U
private abbrev q (U : (Y K).affineOpens) := Ideal.Quotient.mk ((I K).ideal U)
private abbrev σ (U : (Y K).affineOpens) :=
  originalCobleDVRSecondActualConormalQuotientStructureRingIso K (v K) U
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev Z (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev B := Proj.basicOpen (grade K) (formA K)

omit [CharZero K] [IsAlgClosed K] in
private theorem hBase (i : Fin 2) : B K≤Z K i := by
  have h : B K=Z K 0⊓Z K 1 := originalCobleGammaBinaryCover_A_overlap K
  fin_cases i
  · exact h.le.trans inf_le_left
  · exact h.le.trans inf_le_right

def originalCobleDVRSecondActualBalancedGammaPatchDelta {b : Bool} (S : C K A r s b) :
    D K (V K A r s S) := by
  cases S with
  | finite _ _ => exact originalCobleDVRActualGammaAFiniteEulerDelta K A
  | reciprocal _ _ => exact originalCobleDVRActualGammaAReciprocalEulerDelta K A
  | offA T _ => exact ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b T) Polynomial.X)^2

private theorem actual_GammaA_y_quotient_read (r : Q K A) :
    let U₀ := U K A
    let hB := original_Coble_DVR_GammaA_native_binary_range K A r
    q K U₀ (originalCobleDVRActualGammaAFrameUnitSection K A A.y) =
      originalCobleDVRSecondAxisNativePolyRead K (v K) U₀ (B K) hB 1 (hBase K 1) Polynomial.X := by
  intro U₀ hB
  let x := originalCobleDVRActualGammaAFrameUnitSection K A A.y
  have hres : originalCobleDVRSecondAffineRestriction K (v K) (le_rfl : U₀≤U₀) x=x := by
    change (Y K).presheaf.map (homOfLE (show U₀.val≤U₀.val from le_rfl)).op x=x
    have h : homOfLE (show U₀.val≤U₀.val from le_rfl)=𝟙 U₀.val := Subsingleton.elim _ _
    rw [h,op_id]
    exact ConcreteCategory.congr_hom ((Y K).presheaf.map_id (op U₀.val)) x
  exact (congrArg (q K U₀) hres.symm).trans
    (original_Coble_chosen_physical_GammaA_y_is_actual_binary_XZ K A U₀ le_rfl (B K) hB (hBase K 1))

private theorem actual_GammaA_x_quotient_read (r : Q K A) :
    let U₀ := U K A
    let hB := original_Coble_DVR_GammaA_native_binary_range K A r
    originalCobleDVRActualGammaAReciprocalCoordinate K A =
      originalCobleDVRSecondAxisNativePolyRead K (v K) U₀ (B K) hB 0 (hBase K 0) Polynomial.X := by
  intro U₀ hB
  let x := originalCobleDVRActualGammaAReciprocalCoordinate K A
  let y := q K U₀ (originalCobleDVRActualGammaAFrameUnitSection K A A.y)
  let X := originalCobleDVRSecondAxisNativePolyRead K (v K) U₀ (B K) hB 0 (hBase K 0) Polynomial.X
  let Y := originalCobleDVRSecondAxisNativePolyRead K (v K) U₀ (B K) hB 1 (hBase K 1) Polynomial.X
  have hy : y=Y := actual_GammaA_y_quotient_read K A r
  have hxy : x*y=1 := originalCobleDVRActualGammaA_reciprocal_mul_y K A
  have hXY : X*Y=1 :=
    originalCobleDVRSecondAxisNative_actual_reciprocal_coordinates K (v K) U₀ (B K) hB (hBase K 0) (hBase K 1)
  have hu : IsUnit y := originalCobleDVRActualGammaA_y_isUnit K A
  exact hu.mul_right_cancel (hxy.trans
    ((congrArg (X*·) hy).trans hXY).symm)

theorem original_Coble_DVR_second_actual_balanced_Gamma_patch_delta_read
    {b : Bool} (S : C K A r s b) :
    let hW : W K A r s S≤(E K)⁻¹ᵁ Z K (k b) :=
      original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S
    σ K (V K A r s S) (originalCobleDVRSecondActualBalancedGammaPatchDelta K A r s S) =
      (originalCobleActualBalancedGammaBinaryAxisCoordinate K (k b) (W K A r s S) hW)^2 := by
  cases S with
  | finite hb X =>
    subst b
    let U₀ := U K A
    let hB := original_Coble_DVR_GammaA_native_binary_range K A r
    let y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
    have h : σ K U₀ (q K U₀ y)=
        originalCobleActualBalancedGammaBinaryAxisCoordinate K 1 ((c K)⁻¹ᵁ U₀.val)
          (((originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) U₀ (B K)).mp hB).trans
            ((E K).preimage_mono (hBase K 1))) :=
      (congrArg (σ K U₀) (actual_GammaA_y_quotient_read K A r)).trans
        (original_Coble_DVR_second_actual_conormal_native_binary_axis_coordinate K U₀ (B K) hB 1 (hBase K 1))
    exact (congrArg (σ K U₀) (map_pow (q K U₀) y 2)).trans
      ((map_pow (σ K U₀) _ _).trans (congrArg (·^2) h))
  | reciprocal hb X =>
    subst b
    let U₀ := U K A
    let hB := original_Coble_DVR_GammaA_native_binary_range K A r
    let x := originalCobleDVRActualGammaAReciprocalCoordinate K A
    have h : σ K U₀ x=
        originalCobleActualBalancedGammaBinaryAxisCoordinate K 0 ((c K)⁻¹ᵁ U₀.val)
          (((originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) U₀ (B K)).mp hB).trans
            ((E K).preimage_mono (hBase K 0))) :=
      (congrArg (σ K U₀) (actual_GammaA_x_quotient_read K A r)).trans
        (original_Coble_DVR_second_actual_conormal_native_binary_axis_coordinate K U₀ (B K) hB 0 (hBase K 0))
    exact (map_pow (σ K U₀) x 2).trans (congrArg (·^2) h)
  | offA T X =>
    let B₀ := originalCobleDVRSecondPhysicalAxisBaseOpen K b
    let y := originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b T Polynomial.X
    have hB : B₀≤Z K (k b) := inf_le_left
    have h : σ K T.r.U y=
        originalCobleActualBalancedGammaBinaryAxisCoordinate K (k b) ((c K)⁻¹ᵁ T.r.U.val)
          (((originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) T.r.U B₀).mp T.hV).trans
            ((E K).preimage_mono hB)) :=
      original_Coble_DVR_second_actual_conormal_native_binary_axis_coordinate K T.r.U B₀ T.hV (k b) hB
    exact (map_pow (σ K T.r.U) y 2).trans (congrArg (·^2) h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
