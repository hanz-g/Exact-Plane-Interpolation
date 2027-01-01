import BiranIIOriginalSmallNefDirichlet
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

/-! Paper II, Lemma 4.4, actual finite signed integral witness: on a nonnegative real unit
direction with sum less than three, an irrational coordinate forces a single integer class of
nonnegative degree, negative pairing and strictly positive doubled Riemann--Roch polynomial. The
proof is the manuscript's shifted simultaneous approximation, with explicit finite error bounds
instead of a sequence limit. -/
namespace BiranII
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem original_small_unit_irrational_rr_witness
    {n : ℕ} (w : Fin n → ℝ) (hW : ∀ i, 0 ≤ w i)
    (hIso : (∑ i, (w i)^2) = 1) (hSmall : (∑ i, w i) < 3)
    (i : Fin n) (hi : Irrational (w i)) :
    ∃ (d : ℤ) (m : Fin n → ℤ), -2 ≤ d ∧
      (d : ℝ) - ∑ j, w j * (m j : ℝ) < 0 ∧
      0 < (d : ℝ)^2 + 3*(d : ℝ) + 2 -
        ∑ j, ((m j : ℝ)^2 + (m j : ℝ)) := by
  classical
  let s : ℝ := 3 - ∑ j, w j
  have hs : 0 < s := sub_pos.mpr hSmall
  obtain ⟨b,e,hξ₀,hξ₁⟩ := original_irrational_small_signed_error hi
    (show 0 < s/4 from div_pos hs (by norm_num))
  let ξ : ℝ := (b : ℝ)*w i - (e : ℝ)
  have hξ : 0 < ξ := hξ₀
  have hξsmall : ξ < s/4 := hξ₁
  let v (j : Fin n) : ℤ := if j=i then b else 0
  have hVdot : (∑ j, w j*(v j : ℝ)) = (b : ℝ)*w i := by
    rw [Finset.sum_eq_single i]
    · have hvi : v i = b := by simp [v]
      rw [hvi]
      exact mul_comm _ _
    · intro j _ h
      simp [v,h]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  let δ : ℝ := min 1 (ξ/8)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hξ (by norm_num))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδξ : δ ≤ ξ/8 := min_le_right _ _
  let M (j : Fin n) : ℝ := |(v j : ℝ)| + 1
  let C : ℝ := |(e : ℝ)^2 + 3*(e : ℝ) + 2| + ∑ j, ((M j)^2 + M j)
  have hC : 0 ≤ C := by
    dsimp [C,M]
    positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (|(e : ℝ)| + 4*C/s + 1)
  obtain ⟨q,p,hq,hAp⟩ := original_exists_large_simultaneous_approximation w D hδ
  have hqD : (D : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hq)
  have hqC : 4*C < (q : ℝ)*s := by
    apply (div_lt_iff₀ hs).mp
    linarith [abs_nonneg (e : ℝ)]
  have hDegree : -2 ≤ (q : ℤ)+e := by
    have hQR : (-2 : ℝ) ≤ (q : ℝ)+(e : ℝ) := by
      linarith [neg_abs_le (e : ℝ),div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC) hs.le]
    exact_mod_cast hQR
  let α (j : Fin n) : ℝ := (p j : ℝ)-(q : ℝ)*w j
  have hα (j : Fin n) : |α j| < δ := by
    change |(p j : ℝ)-(q : ℝ)*w j| < δ
    rw [abs_sub_comm]
    exact hAp j
  let err : ℝ := ∑ j, w j*α j
  have hErr : |err| ≤ ξ/2 := by
    calc
      |err| ≤ ∑ j, |w j*α j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, w j*δ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (hW j)]
        exact mul_le_mul_of_nonneg_left (hα j).le (hW j)
      _ = (∑ j,w j)*δ := (Finset.sum_mul _ _ _).symm
      _ ≤ 3*δ := mul_le_mul_of_nonneg_right hSmall.le hδ.le
      _ ≤ ξ/2 := by linarith
  let r (j : Fin n) : ℝ := α j+(v j : ℝ)
  let m (j : Fin n) : ℤ := p j+v j
  have hMpos (j : Fin n) : 0 ≤ M j := by dsimp [M]; positivity
  have hrAbs (j : Fin n) : |r j| ≤ M j := by
    calc
      |r j| ≤ |α j|+|(v j : ℝ)| := abs_add_le _ _
      _ ≤ M j := by
        have h := (hα j).le.trans hδ1
        dsimp [M]
        linarith
  have hRbound : (∑ j, ((r j)^2+r j)) ≤ ∑ j, ((M j)^2+M j) := by
    apply Finset.sum_le_sum
    intro j _
    have hPow : (r j)^2 ≤ (M j)^2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (hMpos j)]; exact hrAbs j)
    exact add_le_add hPow ((le_abs_self _).trans (hrAbs j))
  have hDotR : (∑ j,w j*r j) = err + (b : ℝ)*w i := by
    simp only [r,mul_add,Finset.sum_add_distrib,hVdot,err]
  have hm (j : Fin n) : (m j : ℝ) = (q : ℝ)*w j+r j := by
    dsimp [m,r,α]
    push_cast
    ring
  have hDot : (∑ j,w j*(m j : ℝ)) = (q : ℝ)+∑ j,w j*r j := by
    calc
      _ = ∑ j, ((q : ℝ)*(w j)^2+w j*r j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hm]
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hIso,mul_one]
  have hSumRR : (∑ j, ((m j : ℝ)^2+(m j : ℝ))) =
      (q : ℝ)^2 + 2*(q : ℝ)*(∑ j,w j*r j) +
        (q : ℝ)*(∑ j,w j) + ∑ j, ((r j)^2+r j) := by
    calc
      _ = ∑ j, ((q : ℝ)^2*(w j)^2 + 2*(q : ℝ)*(w j*r j) +
          (q : ℝ)*w j + ((r j)^2+r j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hm]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,hIso,mul_one]
  have hCoeff : s/4 < s-2*ξ-2*err := by
    linarith [(abs_le.mp hErr).2]
  have hProd : C < (q : ℝ)*(s-2*ξ-2*err) := by
    have h : C < (q : ℝ)*(s/4) := by linarith [hqC]
    exact h.trans (mul_lt_mul_of_pos_left hCoeff hqPos)
  have hConst : -C ≤ (e : ℝ)^2+3*(e : ℝ)+2 - ∑ j, ((r j)^2+r j) := by
    dsimp [C]
    linarith [neg_abs_le ((e : ℝ)^2+3*(e : ℝ)+2),hRbound]
  have hRR : ((q : ℝ)+(e : ℝ))^2 + 3*((q : ℝ)+(e : ℝ)) + 2 -
      ∑ j, ((m j : ℝ)^2+(m j : ℝ)) =
      (q : ℝ)*(s-2*ξ-2*err) +
        ((e : ℝ)^2+3*(e : ℝ)+2 - ∑ j, ((r j)^2+r j)) := by
    rw [hSumRR,hDotR]
    dsimp [s,ξ]
    ring
  refine ⟨(q : ℤ)+e,m,hDegree,?_,?_⟩
  · push_cast
    rw [hDot,hDotR]
    have hLo := (abs_le.mp hErr).1
    dsimp [ξ] at hLo hξ
    linarith
  · push_cast
    rw [hRR]
    linarith

end
end BiranII
