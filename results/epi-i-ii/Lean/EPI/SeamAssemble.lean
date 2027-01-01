import EPI.SeamFamily

/-! From the regularized equations to a section of the actual plane system, with all ten point conditions and the global degree bound. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {G : Fin (m+1) → R K} {g' : Fin (m+1) → A}

variable {P₀ : K × K} {h : K}

theorem accumulate {p : K × K} (u : j ∈ markedIdeal p ^ 2)
    (l : ℕ → ℕ) (b : ∀ i, W i ∈ markedIdeal p ^ l i.val)
    (z : ∀ i : Fin (m+1), n ≤ l i.val + 2*i.rev.val) :
    assemble j h W ∈ markedIdeal p ^ n := by
  rw [assemble,eval_poly]
  apply Ideal.sum_mem
  intro i _
  have a := Ideal.pow_mem_pow u i.rev.val
  rw [← pow_mul] at a
  apply Ideal.pow_le_pow_right (z i)
  rw [pow_add]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (b i) a)

theorem Family.order (u : j ∈ markedIdeal (0,0) ^ 2) (z : Family j f P₀ h W G)
    (t : shift P₀ j = j + C h * f) :
    assemble j h W ∈ markedIdeal P₀ ^ (1+2*m) := by
  have a : assemble j h (row j f P₀ h W G) ∈ markedIdeal (0,0) ^ (1+2*m) :=
    accumulate u (fun i => 1+2*i) z.equations (by intro i;have := rev_total i;omega)
  rw [← z.identity t,marked_iff,unshift] at a
  exact (marked_iff _ _ _).mpr a

theorem stack_degree (d : j.totalDegree ≤ 6)
    (l : ∀ i, (W i).totalDegree ≤ 6*i.val+1) :
    (assemble j h W).totalDegree ≤ 6*m+1 := by
  rw [assemble,eval_poly]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_mul _ _) (totalDegree_pow _ _)).trans
  rw [totalDegree_C,mul_zero,add_zero]
  have a := (totalDegree_pow j i.rev.val).trans (Nat.mul_le_mul_left _ d)
  have := l i
  have := rev_total i
  omega

theorem assembled_section (p : v 0 = (0,0)) (u : j ∈ sections v J)
    (l : ∀ i, W i ∈ sections v (layer i.val 0)) (z : Family j f P₀ h W G)
    (t : shift P₀ j = j + C h * f) :
    assemble j h W ∈ sections (Function.update v 0 P₀) (layer m (1+2*m)) := by
  have a (i) : j ∈ markedIdeal (v i) ^ 2 := (mem_sections.mp u).2 i
  refine mem_sections.mpr ⟨?_,fun i => ?_⟩
  · simp only [layer,systemClass,Int.toNat_natCast]
    apply stack_degree (mem_sections.mp u).1
    intro i
    simpa only [layer,systemClass,Int.toNat_natCast] using (mem_sections.mp (l i)).1
  by_cases y : i = 0
  · subst i
    rw [Function.update_self]
    simp only [layer,systemClass,ordersOf]
    have b := a 0
    rw [p] at b
    exact z.order b t
  rw [Function.update_of_ne y]
  have k (r : Fin (m+1)) := other_order (d:=6*r.val+1) (m:=0) (n:=2*r.val-1) (l r) y
  simp only [layer,systemClass,ordersOf,ite_eq_right y,Int.toNat_natCast]
  apply accumulate (a i) (fun i => 2*i-1) k
  intro i
  have := rev_total i
  omega

end
end EPI.Incidence.Coble.Seam
