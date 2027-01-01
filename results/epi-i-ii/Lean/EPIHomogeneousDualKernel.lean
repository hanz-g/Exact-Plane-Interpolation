import EPIFirstOrderSurfaceLift

/-! Reduction in the fixed homogeneous degree has precisely epsilon multiples for kernel. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Deform
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {w : Motion K} {a : Div} {f : Bin K}
variable {n : ℕ}

theorem eps_kernel (F : planeGrading (D K) n)
    (h : MvPolynomial.map (residue K) (value F) = 0) :
    ∃ H : planeGrading (D K) n, F = eps (1 : K) • H := by
  let P := value F
  have hp : P.totalDegree ≤ n := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
    (homogeneousChartEquiv (D K) n F).property
  obtain ⟨H,hH,_⟩ := constant_form ((dual_degree P).trans hp)
  refine ⟨H,(homogeneousChartEquiv (D K) n).injective ?_⟩
  rw [LinearEquiv.map_smul]
  apply Subtype.ext
  change P = eps (1 : K) • value H
  rw [hH]
  apply MvPolynomial.ext
  intro b
  rw [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,MvPolynomial.coeff_map,smul_eq_mul,mul_comm,scale_eps,mul_one]
  have hz : (P.coeff b).fst = 0 := by
    change ((value F).coeff b).fst = 0
    rw [← base_coeff,h]
    rfl
  apply TrivSqZeroExt.ext
  · exact hz
  · exact (dual_coeff P b).2.symm

theorem eps_difference (F G : planeGrading (D K) n)
    (h : MvPolynomial.map (residue K) (value F) = MvPolynomial.map (residue K) (value G)) :
    ∃ H : planeGrading (D K) n, F-G = eps (1 : K) • H := by
  apply eps_kernel
  rw [value,Submodule.coe_sub,map_sub,map_sub,sub_eq_zero]
  exact h

end
end EPI.Incidence.Coble.Hartogs
