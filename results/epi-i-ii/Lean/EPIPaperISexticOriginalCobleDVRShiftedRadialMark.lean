import EPIPaperISexticOriginalCobleDVRSecondSelectedSections

/-! The exact relative translated radial polynomial on the actual moving
Coble marks. The separator is the already verified same-roster
separator. Nothing is replaced by an arbitrary lift of the old radius. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "p" => originalCobleDVRMarkedArc K v

def originalCobleDVRShiftedRadialPolynomial (i : Fin 10) (c : K) : Plane K :=
  axis p i 0 + MvPolynomial.C (PowerSeries.C c) * axis p i 1

theorem original_coble_DVR_shifted_radius_literal (i : Fin 10) (c : K) :
    originalCobleDVRShiftedRadialPolynomial K v i c =
      (MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (PowerSeries.C (originalCobleOldRosterA K i) +
          PowerSeries.C ((v i).1) * PowerSeries.X)) +
      MvPolynomial.C (PowerSeries.C c) *
        (MvPolynomial.X (1 : Fin 2) -
          MvPolynomial.C (PowerSeries.C (originalCobleOldRosterB K i) +
            PowerSeries.C ((v i).2) * PowerSeries.X)) := rfl

theorem original_coble_DVR_shifted_radius_nonzero (i : Fin 10) (c : K) :
    originalCobleDVRShiftedRadialPolynomial K v i c ≠ 0 := by
  let f : Plane K →+* Base K := MvPolynomial.eval
    (Fin.cases ((p i).1 + 1) (fun _ => (p i).2))
  have h₀ : f (axis p i 0) = 1 := by
    change f (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C ((p i).1)) = _
    simp only [f, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Fin.cases_zero, add_sub_cancel_left]
  have h₁ : f (axis p i 1) = 0 := by
    change f (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C ((p i).2)) = _
    simp only [f, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, Fin.cases_succ, sub_self]
  have h : f (originalCobleDVRShiftedRadialPolynomial K v i c) = 1 := by
    rw [originalCobleDVRShiftedRadialPolynomial, map_add, map_mul, h₀, h₁, mul_zero, add_zero]
  intro hz
  exact one_ne_zero (h.symm.trans ((congrArg f hz).trans (map_zero f)))

theorem original_coble_DVR_actual_separator_nonzero (i : Fin 10) : separator p i ≠ 0 := by
  intro hs
  apply separator_residue_at_mark_ne p (originalCobleDVRMarkedArc_central_injective K v) i
  rw [hs, map_zero, map_zero]

def originalCobleDVRShiftedRadialIndex (i : Fin 10) (c : K) : actualReesIndex (center p) := by
  let s := separator p i
  let w := originalCobleDVRShiftedRadialPolynomial K v i c
  refine ⟨s*w, ?_, mul_ne_zero (original_coble_DVR_actual_separator_nonzero K v i)
    (original_coble_DVR_shifted_radius_nonzero K v i c)⟩
  have h₀ := denominator_mem_center p i 0
  have h₁ := (center p).mul_mem_left (MvPolynomial.C (PowerSeries.C c))
    (denominator_mem_center p i 1)
  have hEq : s*w = s * axis p i 0 +
      MvPolynomial.C (PowerSeries.C c) * (s * axis p i 1) := by
    unfold w originalCobleDVRShiftedRadialPolynomial
    ring
  rw [hEq]
  exact (center p).add_mem h₀ h₁

abbrev originalCobleDVRShiftedRadialOpen (i : Fin 10) (c : K) :
    (originalCobleDVRFirstGlued K v).affineOpens :=
  originalCobleDVRSelectedGluedAffineOpen K v (originalCobleDVRShiftedRadialIndex K v i c) (separator p i)

theorem original_coble_DVR_shifted_radius_specializes (i : Fin 10) (c : K) :
    MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
        (originalCobleDVRShiftedRadialPolynomial K v i c) =
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (originalCobleOldRosterA K i)) +
        MvPolynomial.C c * (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (originalCobleOldRosterB K i)) := by
  rw [original_coble_DVR_shifted_radius_literal]
  simp only [map_add, map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_C,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_zero, mul_zero, add_zero]

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
