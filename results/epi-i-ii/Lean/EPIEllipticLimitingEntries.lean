import EPIEllipticSingleFrequency

/-! The actual entries of the limiting matrix, including a possible second frequency in the same block. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}
variable {d j : ℕ}

theorem length_cast (b : Balanced n h l) (i : Fin (n+1)) :
    (l i:K) = (len l i:K) := by
  have a := b.positive i (Nat.le_of_lt_succ i.isLt)
  rw [len,← Int.cast_natCast,Int.toNat_of_nonneg a.le]

theorem limiting_entries (b : Balanced n h l) (N : ℤ) (Λ ξ : K) (r c : Index n l) :
    limiting n N l Λ ξ r c =
      mode N l ξ r c.1 (freq N l c.1 c.2) +
        if freq N l c.1 c.2 = l c.1 then
          Λ⁻¹ * mode N l ξ r (n-c.1) (freq N l c.1 c.2 - h) else 0 := by
  obtain ⟨i,k⟩ := c
  rw [limiting,Matrix.transpose_apply,LinearMap.toMatrix'_apply,
    limitMap,LinearMap.comp_apply,evaluate_at]
  simp only
  rw [← column_mode b r i]
  have a : i.rev.val = n-i.val := by simp
  have s : l i + l i.rev = h := by rw [a]; exact b.comp _ (by omega)
  by_cases t : Tied N l i
  · rw [ite_eq_left t]
    by_cases z : k.val+1 = len l i
    · have p := (label_end N l i k).mpr ⟨t,z⟩
      rw [ite_eq_left z,ite_eq_left p,p,← a,← column_mode b r i.rev,
        show l i-h = -l i.rev by omega,Int.cast_neg,length_cast b i,length_cast b i.rev]
    rw [ite_eq_right z,ite_eq_right (mt (label_end N l i k).mp (fun y => z y.2)),add_zero]
    simp only [freq,ite_eq_left t,Int.cast_sub,Int.cast_mul,Int.cast_add,
      Int.cast_natCast,Int.cast_ofNat,Int.cast_one,length_cast b]
  rw [ite_eq_right t,ite_eq_right (mt (label_end N l i k).mp (fun y => t y.1)),add_zero]
  simp only [freq,ite_eq_right t,Int.cast_sub,Int.cast_mul,Int.cast_add,
    Int.cast_natCast,Int.cast_ofNat,Int.cast_one,length_cast b]

end
end EPI.Elliptic
