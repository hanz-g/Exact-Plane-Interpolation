import EPIPaperISexticOriginalCobleOppositeLeadingGraphScalars
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
/-! The original characteristic-zero E0 roster, with its literal two seeds, mates and five
lifted rotations. The polynomial P20 is exactly a polynomial in X^5, and c_{rho a}=c_a. No
numerical root/rank test is rerun; distinctness follows from the twenty squared branches. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleFiveRotation (j : Fin 5) : K :=
  EPI.Roster.embed K (EPI.Roster.model.rotation j)

def originalCobleFiveRepresentative (i : Bool × Fin 2) : K :=
  EPI.Roster.embed K
    (if i.1 then EPI.Roster.model.quotient i.2*EPI.Roster.model.seed i.2
      else EPI.Roster.model.seed i.2)

theorem original_Coble_five_rotation_pow (j : Fin 5) :
    (originalCobleFiveRotation K j)^5=1 := by
  rw [originalCobleFiveRotation,←map_pow,EPI.Roster.model.rotation_fifth,map_one]

theorem original_Coble_five_rotation_ne_zero (j : Fin 5) :
    originalCobleFiveRotation K j≠0 := by
  intro h
  have e := original_Coble_five_rotation_pow K j
  rw [h,zero_pow (by decide : (5:ℕ)≠0)] at e
  exact zero_ne_one e

theorem original_Coble_five_rotation_zero :
    originalCobleFiveRotation K 0=1 := by
  have hR : EPI.Roster.roster.rotation 0=1 :=
    (EPI.Roster.lift_rotation 0).unique
      ⟨EPI.Roster.roster.rotation_fifth 0,EPI.Roster.roster.rotation_residue 0⟩
      ⟨one_pow _,by rw [map_one]; rfl⟩
  have hO : EPI.Roster.model.rotation 0=1 := Subtype.ext hR
  rw [originalCobleFiveRotation,hO,map_one]

theorem original_Coble_five_branch_rotation (b : Bool) (i : Fin 2) (j : Fin 5) :
    originalCobleEulerAllBranchParameter K (b,(i,j)) =
      originalCobleFiveRotation K j*originalCobleFiveRepresentative K (b,i) := by
  cases b
  · simp [originalCobleFiveRotation,originalCobleFiveRepresentative,originalCobleEulerAllBranchParameter,
      ActualE0FiveLiftRoster.branch,ActualE0FiveLiftRoster.left]
  · simp only [originalCobleFiveRotation,originalCobleFiveRepresentative,originalCobleEulerAllBranchParameter,
      ActualE0FiveLiftRoster.branch,ActualE0FiveLiftRoster.right,ActualE0FiveLiftRoster.left,
      ite_true,map_mul]
    ring

theorem original_Coble_five_representative_eq_branch_zero (b : Bool) (i : Fin 2) :
    originalCobleFiveRepresentative K (b,i)=originalCobleEulerAllBranchParameter K (b,(i,0)) := by
  rw [original_Coble_five_branch_rotation K,original_Coble_five_rotation_zero K,one_mul]

theorem original_Coble_five_representative_ne_zero (i : Bool × Fin 2) :
    originalCobleFiveRepresentative K i≠0 := by
  rcases i with ⟨b,k⟩
  rw [original_Coble_five_representative_eq_branch_zero K]
  exact EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) _

theorem original_Coble_five_rotation_injective :
    Function.Injective (originalCobleFiveRotation K) := by
  intro s t h
  have he : (originalCobleEulerAllBranchParameter K (false,(0,s)))^2 =
      (originalCobleEulerAllBranchParameter K (false,(0,t)))^2 := by
    rw [original_Coble_five_branch_rotation K,original_Coble_five_branch_rotation K,h]
  exact congrArg (fun a : ActualE0BranchIndex => a.2.2) (EPI.Roster.model_separated K he)

private theorem original_five_orbit_product (a : K) (ha : a≠0) :
    (∏ j : Fin 5, (Polynomial.X-Polynomial.C (originalCobleFiveRotation K j*a))) =
      Polynomial.X^5-Polynomial.C (a^5) := by
  classical
  let p : K[X] := ∏ j : Fin 5, (Polynomial.X-Polynomial.C (originalCobleFiveRotation K j*a))
  let q : K[X] := Polynomial.X^5-Polynomial.C (a^5)
  have hp : p.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hq : q.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : (5:ℕ) ≠ 0)
  have hpD : p.natDegree=5 := by
    change (∏ j : Fin 5, (Polynomial.X-Polynomial.C (originalCobleFiveRotation K j*a))).natDegree=5
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]
  have hqD : q.natDegree=5 := Polynomial.natDegree_X_pow_sub_C _
  have hD : p.degree=q.degree := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero,Polynomial.degree_eq_natDegree hq.ne_zero,hpD,hqD]
  have hLt : (p-q).natDegree<5 := by
    by_cases h : p-q=0
    · simp [h]
    · apply (Polynomial.natDegree_lt_iff_degree_lt h).mpr
      have hD' := Polynomial.degree_sub_lt_left hD hp.ne_zero (hp.trans hq.symm)
      rwa [Polynomial.degree_eq_natDegree hp.ne_zero,hpD] at hD'
  let r : Fin 5 → K := fun j => originalCobleFiveRotation K j*a
  have hr : Function.Injective r := fun _ _ e =>
    original_Coble_five_rotation_injective K (mul_right_cancel₀ ha e)
  have he (j : Fin 5) : (p-q).eval (r j)=0 := by
    rw [Polynomial.eval_sub]
    have hp0 : p.eval (r j)=0 := by
      dsimp [p]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [r]
    have hq0 : q.eval (r j)=0 := by
      simp only [q,r,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,mul_pow,
        original_Coble_five_rotation_pow K,one_mul,sub_self]
    rw [hp0,hq0,sub_self]
  have hz := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p-q) hr he (by simpa using hLt)
  exact sub_eq_zero.mp hz

def originalCobleFiveBasePolynomial : K[X] :=
  ∏ i : Bool × Fin 2, (Polynomial.X-Polynomial.C ((originalCobleFiveRepresentative K i)^5))

theorem original_Coble_P20_is_polynomial_in_fifth_power :
    originalCobleEulerAllBranchPolynomial K =
      (originalCobleFiveBasePolynomial K).comp (Polynomial.X^5) := by
  classical
  unfold originalCobleEulerAllBranchPolynomial originalCobleFiveBasePolynomial
  rw [Polynomial.prod_comp]
  simp_rw [Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  simp_rw [original_Coble_five_branch_rotation K]
  exact original_five_orbit_product K (originalCobleFiveRepresentative K (b,i))
    (original_Coble_five_representative_ne_zero K (b,i))

theorem original_Coble_P20_rotation_eval (j : Fin 5) (a : K) :
    (originalCobleEulerAllBranchPolynomial K).eval (originalCobleFiveRotation K j*a) =
      (originalCobleEulerAllBranchPolynomial K).eval a := by
  rw [original_Coble_P20_is_polynomial_in_fifth_power K]
  simp only [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,mul_pow,
    original_Coble_five_rotation_pow K,one_mul]

theorem original_Coble_P20_rotation_derivative (j : Fin 5) (a : K) :
    (originalCobleEulerAllBranchPolynomial K).derivative.eval (originalCobleFiveRotation K j*a) =
      (originalCobleFiveRotation K j)^4 *
        (originalCobleEulerAllBranchPolynomial K).derivative.eval a := by
  rw [original_Coble_P20_is_polynomial_in_fifth_power K,Polynomial.derivative_comp,
    Polynomial.derivative_X_pow]
  simp only [Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    mul_pow,original_Coble_five_rotation_pow K,one_mul]
  ring

theorem original_Coble_five_c_rotation (b : Bool) (i : Fin 2) (j : Fin 5) :
    originalCobleOppositeLeadingGraphC K (b,(i,j)) =
      originalCobleOppositeLeadingGraphC K (b,(i,0)) := by
  unfold originalCobleOppositeLeadingGraphC
  change (((originalCobleEulerAllBranchPolynomial K).eval
    (-originalCobleEulerAllBranchParameter K (b,(i,j)))) /
    (2*originalCobleEulerAllBranchParameter K (b,(i,j))*
      (originalCobleEulerAllBranchPolynomial K).derivative.eval
        (originalCobleEulerAllBranchParameter K (b,(i,j)))))^2 =
    (((originalCobleEulerAllBranchPolynomial K).eval
    (-originalCobleEulerAllBranchParameter K (b,(i,0)))) /
    (2*originalCobleEulerAllBranchParameter K (b,(i,0))*
      (originalCobleEulerAllBranchPolynomial K).derivative.eval
        (originalCobleEulerAllBranchParameter K (b,(i,0)))))^2
  rw [original_Coble_five_branch_rotation K b i j,
    ←original_Coble_five_representative_eq_branch_zero K]
  rw [show -(originalCobleFiveRotation K j*originalCobleFiveRepresentative K (b,i))=
    originalCobleFiveRotation K j*(-originalCobleFiveRepresentative K (b,i)) by ring,
    original_Coble_P20_rotation_eval K,original_Coble_P20_rotation_derivative K]
  have hD : 2*(originalCobleFiveRotation K j*originalCobleFiveRepresentative K (b,i))*
      (originalCobleFiveRotation K j^4*
        (originalCobleEulerAllBranchPolynomial K).derivative.eval (originalCobleFiveRepresentative K (b,i))) =
      2*originalCobleFiveRepresentative K (b,i)*
        (originalCobleEulerAllBranchPolynomial K).derivative.eval (originalCobleFiveRepresentative K (b,i)) := by
    calc
      _ = (originalCobleFiveRotation K j)^5*
        (2*originalCobleFiveRepresentative K (b,i)*
          (originalCobleEulerAllBranchPolynomial K).derivative.eval (originalCobleFiveRepresentative K (b,i))) := by ring
      _ = _ := by rw [original_Coble_five_rotation_pow K,one_mul]
  rw [hD]

end EPIPaperISexticProj.E0AlgebraicSpecialization
