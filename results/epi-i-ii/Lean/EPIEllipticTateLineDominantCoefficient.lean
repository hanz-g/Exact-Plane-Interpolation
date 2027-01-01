import EPIEllipticTateLineMatchedGerms

/-! A unique term of size one prevents cancellation. The bound passes to the limit through finite partial sums, allowing arbitrary residue characteristic. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries

variable [CharZero K] {s : ℤ}

open Finset


omit [CharZero K] [CompleteSpace K] in
theorem close_sums {f : ℤ → K} {b : K} {r : ℝ}
    (h : HasSum f b) (hr : 0 ≤ r) (u : ∀ j, ‖f j‖ ≤ r) : ‖b‖ ≤ r := by
  apply le_of_tendsto h.norm
  apply Filter.Eventually.of_forall
  intro w
  change ‖∑ i ∈ w, f i‖ ≤ r
  classical
  induction w using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,norm_zero] using hr
  | @insert i w hi ih =>
    rw [Finset.sum_insert hi]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (u i) ih)

omit [CharZero K] [CompleteSpace K] in
theorem survives {f : ℤ → K} {b : K} {r : ℝ} (h : HasSum f b)
    (hr : 0 ≤ r) (hr' : r < 1) (hf : f 1 = -1)
    (u : ∀ j, j ≠ 1 → ‖f j‖ ≤ r) : b ≠ 0 := by
  have t : HasSum (fun j : ℤ => if j = 1 then (-1:K) else 0) (-1) := by
    exact hasSum_ite_eq 1 (-1:K)
  have a := close_sums (h.sub t) hr (fun j => by
    by_cases l : j = 1
    · simpa only [l,ite_true,hf,sub_self,norm_zero] using hr
    · simpa only [ite_eq_right l,sub_zero] using u j l)
  intro w
  rw [w,zero_sub,neg_neg,norm_one] at a
  exact hr'.not_ge a

end
end EPI.Elliptic.TateLine
