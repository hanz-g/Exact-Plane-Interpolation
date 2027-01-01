import EPIEllipticTwoEndpoints
import EPI.TailConstants

/-! A finite sufficient bound for the endpoint matrix over any absolute value. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {K : Type*} [Field K] {n : ℕ} {Λ ξ : K}

theorem nat_bound (v : AbsoluteValue K ℝ) (k : ℕ) : v (k:K) ≤ (k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,Nat.cast_succ]
    exact (map_add_le_add v _ _).trans (add_le_add ih v.map_one.le)

def EndpointSystem (Λ ξ : K) (f : Fin (n+1) → K) : Prop :=
  ∀ i : Fin (n+1), f i.rev = 0 ∨
    ∃ (j : Fin (n+1)) (k l : ℕ), k ≤ n ∧
      Λ*f i.rev = (-1)^l * (f i - k*ξ*f j)

theorem endpoint_bound (v : AbsoluteValue K ℝ) (t : 1 + n * v ξ < v Λ)
    {f : Fin (n+1) → K} (e : EndpointSystem Λ ξ f) : f = 0 := by
  obtain ⟨i,_,m⟩ := univ.exists_max_image (fun j => v (f j)) univ_nonempty
  have g : f i = 0 := by
    by_contra r
    have a := e i.rev
    rw [Fin.rev_rev] at a
    obtain ⟨j,k,l,h,u⟩ := a.resolve_left r
    have s := congrArg v u
    rw [v.map_mul,v.map_mul,v.map_pow,v.map_neg,v.map_one,one_pow,one_mul] at s
    have z := v.sub_le_add (f i.rev) (k*ξ*f j)
    rw [v.map_mul,v.map_mul] at z
    have c := (nat_bound v k).trans (show (k:ℝ) ≤ n by exact_mod_cast h)
    have d := mul_le_mul_of_nonneg_right c (v.nonneg ξ)
    have o := mul_le_mul d (m j (mem_univ _)) (v.nonneg _) (mul_nonneg (by positivity) (v.nonneg _))
    have y := add_le_add (m i.rev (mem_univ _)) o
    have b := mul_lt_mul_of_pos_right t (v.pos_iff.mpr r)
    rw [add_mul,one_mul] at b
    exact (not_le_of_gt b) (s.le.trans (z.trans y))
  funext j
  have r := m j (mem_univ j)
  rw [g,map_zero] at r
  exact by_contra fun u => (not_lt.mpr r) (v.pos_iff.mpr u)

end
end EPI.Elliptic
