import EPIPaperISexticOriginalCobleDVRSecondActualEulerFramedCellSourceField

/-! Read the source-frame field of the actual original framed polynomial
cell as the exact already named source frame; do not expand a whole
source-frame overlap composite. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev p_z := originalCobleDVRSecondActualEulerProjection K
private abbrev H := originalActualEulerHOpen K
private abbrev V := originalActualEulerVOpen K
private abbrev p₀ := originalActualEulerP00.{u}
private abbrev pYInf := originalActualEulerPYInfinity.{u}
private abbrev pZInf := originalActualEulerPZInfinity.{u}
private abbrev P (d t : ℕ) (b : TargetFrames K (v K) (p_z K) d) (s : Cell.{u}) :=
  originalCobleDVRSecondActualEulerFramedPolynomialCell K d t b s

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_Coble_actual_Euler_framed_cell_source_direct_restriction (d t : ℕ)
    (b : TargetFrames K (v K) (p_z K) d) (p : Cell.{u})
    (T : (W K (v K)).Opens) (h : T≤(P K d t b p).U) :
    (nativeDirectSubopenFrame h (A K (v K) t) (P K d t b p).sourceFrame).hom =
      (nativeDirectSubopenFrame (show T≤C K (v K) (p_z K) p from h)
        (A K (v K) t) (sourceFrame K (v K) (p_z K) t p)).hom := by
  let h' : T≤C K (v K) (p_z K) p := h
  exact congrArg
    (fun e : FrameAt (A K (v K) t) (C K (v K) (p_z K) p) =>
      (nativeDirectSubopenFrame h' (A K (v K) t) e).hom)
    (original_Coble_actual_Euler_framed_cell_source_field K d t b p)

end EPIPaperISexticProj.E0AlgebraicSpecialization
