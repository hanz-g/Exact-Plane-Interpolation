import EPI.CubicUpper
import EPI.TenSmall

/-! Fixed specializations on each side, a single general marking for
the whole infinite family, and the nine-equal-plus-one systems. -/
namespace EPI.Cubic
open BiranII Module LinearMap EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open MvPolynomial EPIOneMarkedRees
noncomputable section
set_option autoImplicit false
variable (K : Type*) [Field K] [CharZero K]

theorem below_nine {m D : ℕ} (hd : D < 3*m) :
    Function.Injective (atSites (fun _ => m) (onCurve K 9) (D+1)) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro c h
  have hd' := polynomial_degree c
  obtain ⟨a,ha⟩ := nine_rigid m (polynomial K (D+1) c) (hd'.trans hd.le)
    ((atSites_iff_ideal c _ _).mp h)
  apply polynomial_injective K (D+1)
  rw [map_zero,ha]
  by_cases hz : a = 0
  · rw [hz,map_zero,mul_zero]
  have e : (curve K ^ m).totalDegree = 3*m := by
    clear hd h ha
    induction m with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ (curve_ne_zero K))
        (curve_ne_zero K),ih,curve_degree]
      omega
  rw [ha,totalDegree_mul_of_isDomain (pow_ne_zero _ (curve_ne_zero K))
    (C_ne_zero.mpr hz),e] at hd'
  omega

theorem nine_all (m D : ℕ) :
    planeExact (fun _ => m) (onCurve K 9) (D+1) := by
  by_cases h : D < 3*m
  · have e := (space_empty _ _ _).mpr (below_nine K h)
    exact le_antisymm (e.trans_le (Nat.zero_le _)) (space_lower _ _ _)
  · exact planeExact_of_surjective (upper_surjective (fun _ : Fin 9 => m) K
      (fun _ => by omega) (by simp;omega))

def almost (m r : ℕ) : Fin 10 → ℕ := Fin.cons r (fun _ : Fin 9 => m)

theorem almost_length (m r : ℕ) : jetLength (almost m r) = tri r + 9*tri m := by
  simp [jetLength,almost,Fin.sum_univ_succ]

theorem almost_generic {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (D : ℕ)
    (hd : D ≤ 3*m ∨ 9*m + r ≤ 3*D) : genericExact K (almost m r) (D+1) := by
  rcases hd with h|h
  · exact lower_exact K (by simpa [almost] using hr) (by intro i;simp [almost]) h
  · apply upper_generic
    · intro i
      cases i using Fin.cases with
      | zero => simp [almost];omega
      | succ j => simp [almost];omega
    · simp [almost,Fin.sum_univ_succ]
      omega

theorem almost_all {r m : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 3) (hrm : r ≤ m) (D : ℕ) :
    genericExact K (almost m r) (D+1) :=
  almost_generic K hr hrm D (by omega)

def rangeKnown (m D : ℕ) := m ≤ 12 ∨ D ≤ 3*m ∨ 10*m ≤ 3*D

theorem ten_generic {m D : ℕ} (h : rangeKnown m D) :
    genericExact K (fun _ : Fin 10 => m) (D+1) := by
  rcases h with h|h|h
  · exact TenSmall.all_generic K m h (D+1)
  · by_cases hm : m = 0
    · exact TenSmall.all_generic K m (by omega) (D+1)
    · exact lower_exact K (by exact Nat.pos_of_ne_zero hm) (fun _ => le_rfl) h
  · exact upper_generic _ K (fun _ => by omega) (by simpa using h)

theorem ten_common [Uncountable K] :
    ∃ p : Fin 10 → K × K, Function.Injective p ∧ ∀ m D : ℕ, rangeKnown m D →
      planeDim (fun _ => m) p (D+1) = tri (D+1) - 10*tri m ∧
      ((2*D+3)^2 + 9 = 10*(2*m+1)^2 → Function.Bijective (atSites (fun _ => m) p (D+1))) := by
  obtain ⟨p,hp,he⟩ := all_generic (K := K) (ι := Fin 10)
  refine ⟨p,hp,fun m D h => ?_⟩
  have hx := he _ _ (ten_generic K h)
  refine ⟨by rw [← TenSmall.length_eq];exact hx,fun e => bijective_of_square hx ?_⟩
  rw [TenSmall.length_eq]
  nlinarith [tri_double (D+1),tri_double m]

end
end EPI.Cubic
