import EPIPaperISexticOriginalCobleDVRActualGammaATargetNativeHorizontalRows
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteNativeProjectedRatio
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalNativeCorrectedRow
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau
import EPIPaperISexticOriginalCobleDVRSecondNativeRestrictedIndex

/-! On the true common smaller first-affine V, the four chosen actual
Euler denominator rows are restrictions of the original finite and
reciprocal ordered data. Their exact horizontal square scale is no
longer an assumed row equality. The reciprocal lift restriction is
read in the same actual centre quotient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (J K V)
private abbrev ρ (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  (originalCobleDVRSecondAffineRestriction K (v K) hV).hom
private abbrev L (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V hV
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q : R K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q
private abbrev r (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (z : Y K) (hz : z∈V.val) (t : actualReesIndex (J K (U K A))) :=
  originalCobleDVRSecondNativeRestrictedIndex K (v K) hV z hz t

theorem original_Coble_DVR_GammaA_reciprocal_actual_native_lift_restricted_read
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (W : (S K).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W) (hX : W≤X K 0) (hZ : W≤X K 1) :
    q K V (ρ K A V hV (originalCobleDVRActualGammaAReciprocalCoordinateLift K A)) =
      originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 0 hX Polynomial.X := by
  let x := originalCobleDVRActualGammaAReciprocalCoordinateLift K A
  let y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
  let h := originalCobleDVRSecondNativeCentreRestriction K (v K) hV
  have hx : q K (U K A) x=originalCobleDVRActualGammaAReciprocalCoordinate K A :=
    originalCobleDVRActualGammaA_reciprocal_lift_eq K A
  have hxy₀ : q K (U K A) x*q K (U K A) y=1 :=
    (congrArg (·*q K (U K A) y) hx).trans (originalCobleDVRActualGammaA_reciprocal_mul_y K A)
  have hxy : q K V (ρ K A V hV x)*q K V (L K A V hV A.y)=1 :=
    (congrArg₂ (·*·)
      (originalCobleDVRSecondNativeCentreRestriction_mk K (v K) hV x).symm
      (originalCobleDVRSecondNativeCentreRestriction_mk K (v K) hV y).symm).trans
      ((map_mul h _ _).symm.trans ((congrArg h hxy₀).trans (map_one h)))
  obtain ⟨_,_,hy,_,_,_⟩ :=
    originalCobleDVRActualGammaA_same_frame_common_euler_rows K A V hV W hW hX hZ
  let X := originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 0 hX Polynomial.X
  let b := q K V (L K A V hV A.y)
  let a' := q K V (ρ K A V hV x)
  have hXy : X*b=1 :=
    (congrArg (X*·) hy).trans
      (originalCobleDVRSecondAxisNative_actual_reciprocal_coordinates K (v K) V W hW hX hZ)
  calc
    a' = a'*1 := (mul_one a').symm
    _ = a'*(X*b) := congrArg (a'*·) hXy.symm
    _ = X*(a'*b) := by ring
    _ = X := (congrArg (X*·) hxy).trans (mul_one X)


end EPIPaperISexticProj.E0AlgebraicSpecialization
