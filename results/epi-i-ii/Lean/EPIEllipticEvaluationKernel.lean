import EPIEllipticLimitMap

/-! Extraction of both kinds of columns and the reflected endpoint from the concrete evaluation map. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}

theorem kills_of_evaluate (b : Balanced n h l) (e : 2*N = n+h) (u : Λ ≠ 0)
    (g : ∀ j, (p j).natDegree < len l j)
    (y : evaluate n N l Λ ξ p = 0) : Kills N l Λ ξ p := by
  have k (j : Fin (n+1)) (r : Fin (len l j)) := congrFun y (⟨j,r⟩ : Index n l)
  refine ⟨g,?_,?_,?_⟩
  · intro j z t
    simpa only [evaluate_at,ite_eq_right z,Pi.zero_apply] using k j t
  · intro j a t c d
    let r : Fin (len l j) := ⟨t-1,by omega⟩
    have t' : r.val+1 = t := by dsimp [r]; omega
    have m := k j r
    rw [evaluate_at,ite_eq_left a,ite_eq_right (show r.val+1 ≠ len l j by omega),
      ← Nat.cast_add_one,t',Pi.zero_apply] at m
    exact m
  · intro j a
    have t := (b.tied_rev e).mpr a
    have s := g j.rev
    let r : Fin (len l j.rev) := ⟨len l j.rev-1,by omega⟩
    have m := k j.rev r
    rw [evaluate_at,ite_eq_left t,ite_eq_left (show r.val+1 = len l j.rev by dsimp [r]; omega),
      Pi.zero_apply,Fin.rev_rev] at m
    have f := congrArg (Λ * ·) m
    rw [mul_add,mul_inv_cancel_left₀ u,mul_zero] at f
    rw [value,ite_eq_left t]
    exact f

def limitMap (n : ℕ) (N : ℤ) (l : ℕ → ℤ) (Λ ξ : K) :
    (Index n l → K) →ₗ[K] (Index n l → K) :=
  (evaluate n N l Λ ξ).comp (encode K n l)

theorem limit_injective [CharZero K] (b : Balanced n h l) (e : 2*N = n+h)
    (v : AbsoluteValue K ℝ) (t : 1+n*v ξ < v Λ) :
    Function.Injective (limitMap n N l Λ ξ) := by
  have u : Λ ≠ 0 := v.pos_iff.mp (lt_of_le_of_lt
    (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v.nonneg _))) t)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x g
  exact encode_zero (no_relation (kills_of_evaluate b e u (encode_small b x) g) b e v t)

end
end EPI.Elliptic
