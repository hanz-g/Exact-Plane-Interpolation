import EPICobleManuscriptCriticalStripArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.GroupWithZero.Basic
/-! The integer square test implies the arithmetic hypotheses of Paper I, Proposition 13.1. It
also gives p ≤ 28 for m ≤ 25000 without enumerating degrees or computing interpolation ranks. -/
namespace EPI.CobleManuscriptArithmetic
set_option autoImplicit false

def originalCriticalStripSquare (d m : ℕ) : Prop :=
  0 < m ∧ 10*(m : ℤ)^2 < (d : ℤ)^2 ∧
    ((d : ℤ)+3)^2 < 10*((m : ℤ)+1)^2

theorem original_critical_strip_square_hypotheses (d m : ℕ)
    (hs : originalCriticalStripSquare d m) :
    0≤x d m ∧ 0<r d m ∧ 0<r2 d m := by
  obtain ⟨hm,hL,hU⟩ := hs
  have hm' : (0 : ℤ) < (m : ℤ) := by omega
  have hd' : (0 : ℤ) ≤ (d : ℤ) := by omega
  have hmSq : 0 < ((m : ℤ)+1)^2 := pow_pos (by omega) _
  have hmSq' : 0 < (m : ℤ)^2 := pow_pos hm' _
  refine ⟨?_,?_,?_⟩
  · unfold x
    by_contra h
    have hle : 19*((m : ℤ)+1) ≤ 6*((d : ℤ)+3) := by omega
    have hsq : (19*((m : ℤ)+1))^2 ≤ (6*((d : ℤ)+3))^2 :=
      pow_le_pow_left₀ (by omega) hle 2
    nlinarith
  · unfold r
    by_contra h
    have hle : 19*(d : ℤ) ≤ 60*(m : ℤ) := by omega
    have hsq : (19*(d : ℤ))^2 ≤ (60*(m : ℤ))^2 :=
      pow_le_pow_left₀ (by omega) hle 2
    nlinarith
  · unfold r2 r x
    by_contra h
    have hle : 721*(d : ℤ) ≤ 2280*(m : ℤ) := by omega
    have hsq : (721*(d : ℤ))^2 ≤ (2280*(m : ℤ))^2 :=
      pow_le_pow_left₀ (by omega) hle 2
    nlinarith

theorem original_critical_strip_square_small_p (d m : ℕ)
    (hs : originalCriticalStripSquare d m) (hm : m≤25000) :
    p d m≤28 := by
  obtain ⟨hmPos,_,hU⟩ := hs
  have hPos : (0 : ℤ)<(m : ℤ)+1 := by omega
  have hSq : 0 < ((m : ℤ)+1)^2 := pow_pos hPos _
  -- 316227767/100000000 is a rational strict upper bound on sqrt(10).
  have hUpper : 100000000*((d : ℤ)+3)<316227767*((m : ℤ)+1) := by
    by_contra h
    have hle : 316227767*((m : ℤ)+1) ≤ 100000000*((d : ℤ)+3) := by omega
    have hss : (316227767*((m : ℤ)+1))^2 ≤ (100000000*((d : ℤ)+3))^2 :=
      pow_le_pow_left₀ (by omega) hle 2
    nlinarith
  have hR : r2 d m<174 := by
    unfold r2 r x
    omega
  unfold p
  omega

end EPI.CobleManuscriptArithmetic
