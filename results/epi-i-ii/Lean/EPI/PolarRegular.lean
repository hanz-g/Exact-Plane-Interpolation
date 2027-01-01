import EPI.PolarBlock

/-! Rational germs in one parameter with a prescribed value at zero.
Equalities only need to hold away from finitely many exceptional values.
The field need not have a topology. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

open Polynomial Filter
variable {K : Type*} [Field K] {f g : K → K}

def Regular (f : K → K) : Prop :=
  ∃ p q : K[X], q.eval 0 ≠ 0 ∧ q.eval 0 * f 0 = p.eval 0 ∧
    ∀ᶠ t in cofinite, q.eval t * f t = p.eval t

theorem poly (p : K[X]) : Regular fun t => p.eval t :=
  ⟨p,1,by simp,by simp,Eventually.of_forall fun _ => by simp⟩

theorem regular_const (b : K) : Regular fun _ : K => b := by
  simpa using poly (C b)

theorem param (K : Type*) [Field K] : Regular fun t : K => t := by
  simpa using poly (X : K[X])

theorem Regular.congr (hf : Regular f) (h : f 0 = g 0)
    (e : ∀ᶠ t in cofinite, f t = g t) : Regular g := by
  obtain ⟨p,q,u,v,a⟩ := hf
  exact ⟨p,q,u,h ▸ v,(a.and e).mono (fun _ b => b.2 ▸ b.1)⟩

theorem Regular.nonzero (hf : Regular f) (h : f 0 ≠ 0) : ∀ᶠ t in cofinite, f t ≠ 0 := by
  obtain ⟨p,q,u,v,a⟩ := hf
  have hp : p ≠ 0 := by
    intro b
    rw [b,eval_zero] at v
    exact mul_ne_zero u h v
  filter_upwards [eventually_cofinite_not_isRoot hp,a] with t ht et
  intro b
  exact ht (by rw [IsRoot,← et,b,mul_zero])

theorem Regular.mul (hf : Regular f) (hg : Regular g) :
    Regular (fun t => f t*g t) := by
  obtain ⟨p,q,u,v,a⟩ := hf
  obtain ⟨r,s,w,x,b⟩ := hg
  refine ⟨p*r,q*s,by rw [eval_mul];exact mul_ne_zero u w,?_,?_⟩
  · rw [eval_mul,eval_mul,← v,← x];ring
  filter_upwards [a,b] with t ht gt
  rw [eval_mul,eval_mul,← ht,← gt];ring

theorem Regular.add (hf : Regular f) (hg : Regular g) :
    Regular (fun t => f t+g t) := by
  obtain ⟨p,q,u,v,a⟩ := hf
  obtain ⟨r,s,w,x,b⟩ := hg
  refine ⟨p*s+q*r,q*s,by rw [eval_mul];exact mul_ne_zero u w,?_,?_⟩
  · simp only [eval_mul,eval_add,← v,← x];ring
  filter_upwards [a,b] with t ht gt
  simp only [eval_mul,eval_add,← ht,← gt];ring

theorem Regular.neg (hf : Regular f) : Regular (fun t => -f t) := by
  simpa using (regular_const (-1:K)).mul hf

theorem Regular.inv (hf : Regular f) (h : f 0 ≠ 0) : Regular (fun t => (f t)⁻¹) := by
  have c := hf.nonzero h
  obtain ⟨p,q,u,v,a⟩ := hf
  refine ⟨q,p,by rw [← v];exact mul_ne_zero u h,?_,?_⟩
  · rw [← v,mul_assoc,mul_inv_cancel₀ h,mul_one]
  filter_upwards [a,c] with t ht gt
  rw [← ht,mul_assoc,mul_inv_cancel₀ gt,mul_one]


theorem Regular.pow (hf : Regular f) (n : ℕ) : Regular (fun t => f t^n) := by
  induction n with
  | zero => simpa using regular_const (1:K)
  | succ n h => simpa only [pow_succ] using h.mul hf

theorem regular_sum {I : Type*} (s : Finset I) (v : K → I → K)
    (h : ∀ i, Regular fun t => v t i) : Regular (fun t => ∑ i ∈ s, v t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular_const (0:K)
  | insert i s e ih => simpa only [Finset.sum_insert e] using (h i).add ih

theorem regular_prod {I : Type*} (s : Finset I) (v : K → I → K)
    (h : ∀ i, Regular fun t => v t i) : Regular (fun t => ∏ i ∈ s, v t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular_const (1:K)
  | insert i s e ih => simpa only [Finset.prod_insert e] using (h i).mul ih

def Entries (A : K → Matrix J J K) := ∀ i j, Regular (fun t => A t i j)

theorem Entries.det {A : K → Matrix J J K} (h : Entries A) :
    Regular (fun t => (A t).det) := by
  simp_rw [det_apply']
  refine regular_sum _ _ fun s => (regular_const _).mul ?_
  exact regular_prod _ _ fun j => h (s j) j

end
end EPI.Polar
