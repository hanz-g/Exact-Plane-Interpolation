import EPI.Strip
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.ModEq

/-! Rational step blocks with arbitrary real initial phase, including wraparound and grid points. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {p q : ℕ}

theorem range_affine (a b : ℝ) (n : ℕ) :
    (∑ i ∈ range n, (a + i * b)) = n*a + (n:ℝ)*(n-1)*b/2 := by
  have s : (∑ i ∈ range n, (i:ℝ))*2 = (n:ℝ)*(n-1) := by
    by_cases e : n = 0
    · simp [e]
    have t := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two n)
    simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,
      Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] using t
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,← s]
  ring

theorem table_perm (a : ℕ) (b : Nat.Coprime p q) (h : 0 < q) (f : ℕ → ℝ) :
    (∑ i ∈ range q, f ((a + p*i)%q)) = ∑ i ∈ range q, f i := by
  let g := fun i => (a+p*i)%q
  have t : Set.InjOn g (↑(range q)) := by
    intro i u j v e
    have d : p*i ≡ p*j [MOD q] :=
      (Nat.ModEq.refl a).add_left_cancel (show a+p*i ≡ a+p*j [MOD q] from e)
    exact (Nat.ModEq.cancel_left_of_coprime b.symm.gcd_eq_one d).eq_of_lt_of_lt
      (mem_range.mp u) (mem_range.mp v)
  have e : (range q).image g = range q := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ h)
    exact (card_image_of_injOn t).ge
  rw [← sum_image (f:=f) t,e]

theorem on_grid {x y : ℝ} {a : ℕ} (h : 0 < q)
    (u : 0 ≤ y) (v : y < 1) (e : (q:ℝ)*x = a+y) (i : ℕ) :
    Int.fract (x + i * ((p:ℝ)/q)) = (((a+p*i)%q:ℕ) + y) / (q:ℝ) := by
  have s : 0 < (q:ℝ) := by exact_mod_cast h
  rw [Int.fract_eq_iff]
  refine ⟨div_nonneg (by positivity) s.le,(div_lt_iff₀ s).mpr ?_,(↑((a+p*i)/q:ℕ):ℤ),?_⟩
  · have r : (((a+p*i)%q:ℕ):ℝ) + 1 ≤ q := by
      exact_mod_cast (show (a+p*i)%q+1 ≤ q by exact Nat.mod_lt _ h)
    linarith
  · have d := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (a+p*i) q)
    simp only [Nat.cast_add,Nat.cast_mul] at d
    rw [Int.cast_natCast]
    field_simp
    linarith

theorem block_rat (b : Nat.Coprime p q) (h : 0 < q) (x : ℝ) :
    |(∑ i ∈ range q, Int.fract (x + i * ((p:ℝ)/q))) - (q:ℝ)/2| ≤ 1/2 := by
  have t : 0 < (q:ℝ) := by exact_mod_cast h
  let a := ⌊(q:ℝ)*Int.fract x⌋₊
  let y := (q:ℝ)*Int.fract x - a
  have u : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le (mul_nonneg t.le (Int.fract_nonneg _)))
  have v : y < 1 := by
    have b : (q:ℝ)*Int.fract x < a+1 := Nat.lt_floor_add_one _
    unfold y
    linarith
  have e (i : ℕ) : Int.fract (x + i * ((p:ℝ)/q)) =
      y/q + (((a+p*i)%q:ℕ):ℝ)*(1/q) := by
    rw [← Int.fract_fract_add,on_grid h u v (show (q:ℝ)*Int.fract x = a+y by dsimp [y];ring)]
    ring
  simp_rw [e]
  rw [table_perm a b h (fun i => y/q + (i:ℝ)*(1/q)),range_affine]
  have d : (q:ℝ)*(y/q) + (q:ℝ)*(q-1)*(1/q)/2 - (q:ℝ)/2 = y-1/2 := by
    field_simp
    ring
  rw [d,abs_le]
  constructor <;> linarith

end
end EPI.Tail
