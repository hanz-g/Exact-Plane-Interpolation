import EPI.CuspBranches

/-! Simultaneous divisibility by the finite branch factors. Evaluation at one branch separates its prime from the product of the other seventeen and from both axes. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

theorem product_linear (x : Point K) : ∏ u, linear x u = finite x := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,mul_comm]
  simp [linear,spot,branch,Image.label,vanishAt,branchForm]

theorem prime (x : Point K) (i : Pairs) : Prime (linear x i) :=
  branch_prime (branch_ne _ _)

theorem distinct (o : Marked.Open x) {i j : Pairs} (t : i ≠ j) :
    eval (spot x i) (linear x j) ≠ 0 := by
  rw [linear,vanishing]
  have b : (some i.1,i.2) ≠ (some j.1,j.2) := by
    simp only [ne_eq,Prod.mk.injEq,Option.some.injEq]
    exact fun a => t (Prod.ext a.1 a.2)
  exact (branch_sep o).distinct _ _ b

theorem avoid_axes (o : Marked.Open x) (i : Pairs) (m : ℕ) : ¬ linear x i ∣ axis K ^ m := by
  intro h
  have t := map_dvd (eval (spot x i)) h
  rw [linear,vanish_self,zero_dvd_iff,map_pow] at t
  exact pow_ne_zero m (by simp [spot,axis,branch,o.nonzero]) t

theorem separate_prod (o : Marked.Open x) (s : Finset Pairs) {i : Pairs} (l : i ∉ s)
    (n : ℕ) : ¬ linear x i ∣ (∏ j ∈ s, linear x j)^n := by
  intro h
  have t := map_dvd (eval (spot x i)) h
  rw [linear,vanish_self,zero_dvd_iff,map_pow,map_prod] at t
  exact pow_ne_zero n (prod_ne_zero_iff.mpr fun j u => distinct (i:=i) (j:=j) o (fun e => l (by rwa [e]))) t

theorem collect (o : Marked.Open x) {q : H 2 K} (h : ∀ i, linear x i ^ n ∣ q)
    (s : Finset Pairs) : (∏ j ∈ s, linear x j)^n ∣ q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s l ih =>
    rw [prod_insert l,mul_pow,mul_comm]
    obtain ⟨r,e⟩ := ih
    have t := h a
    rw [e] at t ⊢
    exact mul_dvd_mul_left _ ((prime x a).pow_dvd_of_dvd_mul_left n (separate_prod o s l n) t)

theorem divide_finite (e : FieldOfDefinition →+* K) (h : F.IsHomogeneous d)
    (t : affine F ∈ sections (site (point e)) (systemClass d m n))
    {q : H 2 K} (l : pull (point e) F = axis K ^ m * q) : finite (point e) ^ n ∣ q := by
  rw [← product_linear]
  apply collect (opens e)
  intro i
  exact (prime (point e) i).pow_dvd_of_dvd_mul_left n (avoid_axes (opens e) _ m)
    (by rw [← l];exact finite_order e i h t)

end
end EPI.Incidence.Coble.Cusp
