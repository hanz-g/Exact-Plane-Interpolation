import EPI.CubicResidual
import EPI.GenericOrder

/-! At nine explicitly marked points the cubic and all of its powers
are rigid in degree 3m. One extra *simple* off-curve condition kills the
whole system for every positive m. -/
namespace EPI.Cubic
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter
open BiranII Module LinearMap EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] [CharZero K]

theorem natural_lossless [Fintype ι] {D : ℕ} (x n : ι → ℕ)
    (hx : Function.Injective x) (hp : ∀ i, 0 < x i)
    (hD : 0 < D) (h : 3*D ≤ ∑ i, n i)
    (f : R K) (hd : f.totalDegree ≤ D)
    (hf : ∀ i, f ∈ markedIdeal (point (x i : K)) ^ n i) : curve K ∣ f := by
  have hpos : 0 < ∑ i, n i * x i := by
    refine lt_of_lt_of_le (show 0 < ∑ i, n i by omega) ?_
    exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right (n i) (hp i)
  have hw : ∑ i, (n i : K) * (x i : K) ≠ 0 := by
    simpa only [Nat.cast_sum,Nat.cast_mul] using
      (Nat.cast_ne_zero (R := K)).mpr hpos.ne'
  exact lossless (fun i => (x i : K)) n hD (Nat.cast_injective.comp hx) h hw f hd hf

def label {r : ℕ} (i : Fin r) : ℕ := i.val + 1

theorem label_inj {r : ℕ} : Function.Injective (@label r) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel h)

def onCurve (K : Type*) [Field K] (r : ℕ) (i : Fin r) : K × K := point (label i : K)

theorem onCurve_inj (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    Function.Injective (onCurve K r) :=
  point_injective.comp (Nat.cast_injective.comp label_inj)

theorem nine_rigid (m : ℕ) (f : R K) (hd : f.totalDegree ≤ 3*m)
    (hf : ∀ i, f ∈ markedIdeal (onCurve K 9 i) ^ m) :
    ∃ c : K, f = curve K ^ m * C c := by
  induction m generalizing f with
  | zero =>
    refine ⟨f.coeff 0,?_⟩
    rw [pow_zero,one_mul]
    exact totalDegree_eq_zero_iff_eq_C.mp (by omega)
  | succ m ih =>
    have hh : curve K ∣ f := natural_lossless (@label 9) (fun _ => m+1)
      label_inj (fun _ => Nat.succ_pos _) (by omega)
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul];omega)
      f hd hf
    obtain ⟨g,rfl⟩ := hh
    by_cases hg : g = 0
    · exact ⟨0,by rw [hg,map_zero,mul_zero,mul_zero]⟩
    have hdeg := drop_degree hg hd
    obtain ⟨c,hc⟩ := ih g (by omega) (fun i =>
      (residual (label i : K) g m).mp (hf i))
    exact ⟨c,by rw [hc,pow_succ',mul_assoc]⟩

theorem nine_and_one {m : ℕ} (q : K × K) (hq : q.2 ≠ q.1^3)
    (f : R K) (hd : f.totalDegree ≤ 3*m)
    (hf : ∀ i, f ∈ markedIdeal (onCurve K 9 i) ^ m)
    (h : f ∈ markedIdeal q) : f = 0 := by
  obtain ⟨c,rfl⟩ := nine_rigid m f hd hf
  have e := eval_zero q h
  rw [map_mul,map_pow,eval_curve,eval_C] at e
  rw [(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hq)),map_zero,mul_zero]

def lowerPoints (K : Type*) [Field K] : Fin 10 → K × K :=
  Fin.cons (0,1) (onCurve K 9)

theorem lower_zero {n : Fin 10 → ℕ} {m D : ℕ}
    (h₀ : 1 ≤ n 0) (h₁ : ∀ i : Fin 9, m ≤ n i.succ) (hd : D ≤ 3*m)
    (c : Lower K (D+1)) (hc : atSites n (lowerPoints K) (D+1) c = 0) : c = 0 := by
  have h := (atSites_iff_ideal c n (lowerPoints K)).mp hc
  apply polynomial_injective K (D+1)
  rw [map_zero]
  refine nine_and_one (m := m) ((0,1) : K × K) (by simp) _
    ((polynomial_degree c).trans hd) ?_ ?_
  · intro i
    have hh := h i.succ
    rw [lowerPoints,Fin.cons_succ] at hh
    exact Ideal.pow_le_pow_right (h₁ i) hh
  · have hh := Ideal.pow_le_pow_right h₀ (h 0)
    rwa [pow_one,lowerPoints,Fin.cons_zero] at hh

theorem lower_injective (K : Type*) [Field K] [CharZero K] {n : Fin 10 → ℕ} {m D : ℕ}
    (h₀ : 1 ≤ n 0) (h₁ : ∀ i : Fin 9, m ≤ n i.succ) (hd : D ≤ 3*m) :
    Function.Injective (atSites n (lowerPoints K) (D+1)) :=
  ker_eq_bot.mp (ker_eq_bot'.mpr fun c => lower_zero h₀ h₁ hd c)

theorem lower_exact (K : Type*) [Field K] [CharZero K] {n : Fin 10 → ℕ} {m D : ℕ}
    (h₀ : 1 ≤ n 0) (h₁ : ∀ i : Fin 9, m ≤ n i.succ) (hd : D ≤ 3*m) :
    genericExact K n (D+1) := by
  have h := (space_empty _ _ _).mpr (lower_injective K h₀ h₁ hd)
  apply generic_of_one _ (lowerPoints K)
  exact le_antisymm (h.trans_le (Nat.zero_le _)) (space_lower _ _ _)

end
end EPI.Cubic
