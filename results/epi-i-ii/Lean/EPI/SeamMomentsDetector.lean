import EPI.SeamMomentsTransport

/-! Detect exact equality by clearing a factor outside each prime. This retains information lost by merely taking residues. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

variable {I : Ideal A} {d x₀ : A}

def annihilates (d : A) : Ideal A where
  carrier := {x | d*x = 0}
  zero_mem' := mul_zero _
  add_mem' := by
    intro x y a b
    exact (mul_add ..).trans (by rw [show d*x = 0 from a,show d*y = 0 from b,add_zero])
  smul_mem' := by
    intro a x b
    change d*(a*x) = 0
    rw [mul_left_comm,show d*x = 0 from b,mul_zero]

theorem detect (r : A) (l : ∀ I : Ideal A, I.IsPrime → ∃ d, d ∉ I ∧ d*r = 0) : r = 0 := by
  by_contra n
  have t : annihilates r ≠ ⊤ := by
    intro b
    have h : 1 ∈ annihilates r := by rw [b];exact Submodule.mem_top
    exact n ((mul_one _).symm.trans h)
  obtain ⟨I,h,k⟩ := Ideal.exists_le_maximal _ t
  obtain ⟨d,w,y⟩ := l I h.isPrime
  exact w (k (show r*d = 0 by rw [mul_comm,y]))

theorem unit_outside (k : I.IsPrime) (u : IsUnit d) : d ∉ I :=
  fun t => k.ne_top (I.eq_top_of_isUnit_mem t u)

theorem avoid_product {ι : Type*} {s : Finset ι} {f : ι → A} (k : I.IsPrime)
    (l : ∀ i ∈ s, f i ∉ I) : ∏ i ∈ s, f i ∉ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact unit_outside k isUnit_one
  | @insert i s n ih =>
    rw [prod_insert n]
    intro t
    exact (k.mem_or_mem t).elim (l i (mem_insert_self ..))
      (ih fun j h => l j (mem_insert_of_mem h))

theorem inside (k : I.IsPrime) (b : ∏ i, f i = 0) : ∃ i, f i ∈ I := by
  by_contra! l
  exact avoid_product k (s:=univ) (fun i _ => l i) (b.symm ▸ I.zero_mem)
end
end EPI.Incidence.Coble.Moments
