import EPIEllipticBinaryLeadingWindow

/-! At any valuation of the argument one parity has a strictly dominant term. The estimate is uniform in the sign of the valuation. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {Y : L₀ˣ} {r : ℤ} {u : ℤ → L₀}


def gaussValue (t : ℕ) (r d : ℤ) := (t:ℤ)*d^2+r*d

theorem gaussian_centre (q : 0 < t) (r : ℤ) :
    ∃ d : ℤ, ∀ e : ℤ, Even (e-d) → e ≠ d → gaussValue t r d < gaussValue t r e := by
  have h : 0 < (t:ℤ) := by omega
  let d := ((t:ℤ)-r)/(2*t)
  have z : -(t:ℤ) < 2*(t:ℤ)*d+r ∧ 2*(t:ℤ)*d+r ≤ t := by
    have a := Int.emod_add_mul_ediv ((t:ℤ)-r) (2*t)
    have l := Int.emod_nonneg ((t:ℤ)-r) (show 2*(t:ℤ) ≠ 0 by omega)
    have u := Int.emod_lt_of_pos ((t:ℤ)-r) (show 0 < 2*(t:ℤ) by omega)
    dsimp only [d]
    omega
  refine ⟨d,fun e v n => ?_⟩
  rw [Int.even_iff] at v
  have c : 0 < (e-d)*((t:ℤ)*(e-d)+ (2*(t:ℤ)*d+r)) := by
    rcases lt_or_gt_of_ne n with a|a
    · apply mul_pos_of_neg_of_neg (by omega)
      have b := mul_le_mul_of_nonneg_left (show e-d ≤ -2 by omega) h.le
      linarith
    apply mul_pos (by omega)
    have b := mul_le_mul_of_nonneg_left (show 2 ≤ e-d by omega) h.le
    linarith
  rw [← sub_pos,show gaussValue t r e - gaussValue t r d =
    (e-d)*((t:ℤ)*(e-d)+ (2*(t:ℤ)*d+r)) by unfold gaussValue;ring]
  exact c

theorem gaussian_finite (q : 0 < t) (r H : ℤ) :
    {d : ℤ | gaussValue t r d < H}.Finite := by
  let M := max H 0 + |r|
  apply (Set.finite_Icc (-M) M).subset
  intro d u
  apply Set.mem_Icc.mpr
  change gaussValue t r d < H at u
  have b := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ t by omega) (sq_nonneg d)
  unfold gaussValue at u
  dsimp [M]
  have i := le_abs_self r
  have j := neg_le_abs r
  constructor
  · by_contra! w
    have k : d < 0 := by omega
    have l : d+r ≤ -1 := by omega
    have m : H < -d := by omega
    nlinarith [mul_nonneg (show 0 ≤ -(d+r)-1 by omega) (neg_nonneg.mpr k.le)]
  by_contra! w
  have k : 0 < d := by omega
  have l : 1 ≤ d+r := by omega
  have m : H < d := by omega
  nlinarith [mul_nonneg (show 0 ≤ d+r-1 by omega) k.le]

end
end EPI.Elliptic.Binary
