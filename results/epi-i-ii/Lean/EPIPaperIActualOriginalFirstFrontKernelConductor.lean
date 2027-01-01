import EPI.CuspBinary
import EPI.SeamNormalBaseMark
import EPI.SeamBlowBaseEnds

/-! Literal front evaluation kernel of the same original marked sextic:
all its homogeneous lifts pull back to multiples of the twenty-branch
conductor, and the actual quartic inverse supplies the reverse local
generator. Existing endpoint and finite-branch divisibility lemmas are
reused; no finite witness or rank is recomputed. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open Finset MvPolynomial EPIOneMarkedRees EPI.PolynomialJet
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.NormalBase
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

/-- The two actual endpoint factors contribute one minus sign. -/
theorem actual_original_first_conductor_eq_neg_axis_finite
    (e : FieldOfDefinition →+* K) :
    EPI.Incidence.Image.conductor (Marked.point e) =
      -(Cusp.axis K * Cusp.finite (Marked.point e)) := by
  have h := Cusp.product_linear (Marked.point e)
  rw [Fintype.prod_prod_type] at h
  change (∏ i : Fin 9, ∏ b : Bool,
    EPI.Incidence.Image.vanishAt (EPI.Incidence.Image.branch (Marked.point e) (some i,b))) =
      Cusp.finite (Marked.point e) at h
  rw [EPI.Incidence.Image.conductor,Fintype.prod_prod_type,Fintype.prod_option,h,Fintype.prod_bool]
  simp [EPI.Incidence.Image.branch,EPI.Incidence.Image.vanishAt,Cusp.axis,mul_comm,mul_assoc]

theorem actual_original_first_front_kernel_homogeneous_pull_conductor_dvd
    (e : FieldOfDefinition →+* K) {d : ℕ} {T : MvPolynomial (Fin 3) K}
    (hT : T.IsHomogeneous d)
    (hm : Coble.affine T ∈ RingHom.ker (ProjectiveMarks.readings (specialList e))) :
    EPI.Incidence.Image.conductor (Marked.point e) ∣ EPI.Incidence.Image.pull (Marked.point e) T := by
  have hs : Coble.affine T ∈
      Coble.sections (Coble.site (Marked.point e)) (Cusp.systemClass d 1 1) := by
    apply Coble.mem_sections.mpr
    refine ⟨?_,fun j => ?_⟩
    · simpa [Cusp.systemClass] using Coble.affine_degree hT
    · have hEval : MvPolynomial.eval (markCoordinate (Coble.site (Marked.point e) j))
          (Coble.affine T) = 0 := congrFun (RingHom.mem_ker.mp hm) j
      have hMem : Coble.affine T ∈ markedIdeal (Coble.site (Marked.point e) j) ^ 1 :=
        Coble.mem_one.mpr hEval
      simpa [Cusp.systemClass,Coble.ordersOf] using hMem
  obtain ⟨q,hq⟩ := Cusp.axis_divides (Marked.point e) hT hs
  obtain ⟨r,hr⟩ := Cusp.divide_finite e hT hs hq
  simp only [pow_one] at hq hr
  refine ⟨-r,?_⟩
  rw [actual_original_first_conductor_eq_neg_axis_finite K e,hq,hr]
  ring

/-- The actual original quartic inverse generator belongs to the exact
front marked kernel and has the required conductor numerator on either
binary standard chart. -/
theorem actual_original_first_front_kernel_conductor_quartic
    (e : FieldOfDefinition →+* K) (Q : NormalBase.Quartics (Marked.point e)) (i : Fin 2) :
    (Q.forms i i).IsHomogeneous 4 ∧
    Coble.affine (Q.forms i i) ∈ RingHom.ker (ProjectiveMarks.readings (specialList e)) ∧
    EPI.Incidence.Image.pull (Marked.point e) (Q.forms i i) =
      EPI.Incidence.Image.conductor (Marked.point e) * X i ^ 4 := by
  refine ⟨(Q.inv i).type i,?_,?_⟩
  · apply RingHom.mem_ker.mpr
    funext j
    change MvPolynomial.eval (markCoordinate (Coble.site (Marked.point e) j))
      (Coble.affine (Q.forms i i)) = 0
    exact Coble.mem_one.mp (NormalBase.through_site Q j i i)
  · exact ((Q.inv i).equations i).trans
      (by rw [mul_assoc,← pow_succ])

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
