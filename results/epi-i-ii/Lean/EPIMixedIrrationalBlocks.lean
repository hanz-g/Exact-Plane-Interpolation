import Mathlib.NumberTheory.DiophantineApproximation.Basic
import EPI.TailConstants
import EPI.TailDiscrepancy

/-! Dirichlet blocks for the varying slope in I §4.3. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

theorem long_blocks {x : ℝ} (hx : Irrational x) (u : 0 ≤ x) (N : ℕ) :
    ∃ p q : ℕ, N < q ∧ p.Coprime q ∧ |x - (p:ℝ)/q| < 1 / (q:ℝ)^2 := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((|x|+1)*N)
  let S := (Set.Icc (-(M:ℤ)) (M:ℤ)) ×ˢ (Set.Iic N)
  let fromPair (s : ℤ × ℕ) : ℚ := s.1 / (s.2:ℚ)
  have e : S.Finite := (Set.finite_Icc _ _).prod (Set.finite_Iic _)
  obtain ⟨z,h,g⟩ := (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
    ).exists_notMem_finite (e.image fromPair)
  change |x - z| < 1 / (z.den:ℝ)^2 at h
  have d : (1:ℝ) ≤ z.den := by exact_mod_cast z.den_pos
  refine ⟨z.num.natAbs,z.den,?_,z.reduced,?_⟩
  · by_contra! hd
    have t : |(z:ℝ)| ≤ |x|+1 := by
      have f : 1 / (z.den:ℝ)^2 ≤ 1 := by
        rw [div_le_iff₀ (by nlinarith : (0:ℝ) < (z.den:ℝ)^2)]
        nlinarith
      have j := abs_add_le x ((z:ℝ)-x)
      rw [add_sub_cancel,abs_sub_comm (z:ℝ) x] at j
      linarith
    have w : |(z.num:ℝ)| < M := by
      rw [show (z.num:ℝ) = (z:ℝ)*z.den by exact_mod_cast (Rat.mul_den_eq_num z).symm,
        abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) z.den)]
      exact (mul_le_mul t (Nat.cast_le.mpr hd) (by positivity) (by positivity)).trans_lt hM
    have l : |z.num| < (M:ℤ) := by exact_mod_cast w
    exact g ⟨(z.num,z.den),⟨abs_le.mp l.le,hd⟩,Rat.num_div_den z⟩
  · have a := abs_abs_sub_abs_le_abs_sub x (z:ℝ)
    rw [abs_of_nonneg u,Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) z.den)] at a
    rw [Rat.cast_def] at h
    simpa using a.trans_lt h

theorem irrational_Z : Irrational Z := by
  have h : Irrational r := by
    unfold r
    rw [irrational_sqrt_ofNat_iff]
    rintro ⟨k,t⟩
    rcases le_or_gt k 3 with h|h <;> nlinarith
  simpa [Z,sub_eq_add_neg,add_comm] using
    (((h.natCast_mul (m:=228) (by decide)).sub_natCast 575).div_natCast (m:=355) (by decide))

end
end EPI.Mixed
