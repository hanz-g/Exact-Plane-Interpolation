import EPI.StripCertificate

/-! Cover intervals of orders by verified instances and explicit
integer gaps. A candidate floor is used only when both inequalities
which exclude every integer degree have actually been checked. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPIShared.ActualAtSitesMatrix BiranII

def noCase (m : ℕ) :=
  let k := 31622776602*m/10000000000
  decide (k^2 ≤ 10*m^2 ∧ 10*(m+1)^2 ≤ (k+4)^2)

theorem excluded {d m : ℕ} (a : Strip d m) (b : noCase m = true) : False := by
  let k := 31622776602*m/10000000000
  have e : k^2 ≤ 10*m^2 ∧ 10*(m+1)^2 ≤ (k+4)^2 := of_decide_eq_true b
  have l : 10*m^2 < d^2 := by exact_mod_cast a.2.2.1
  have u : (d+3)^2 < 10*(m+1)^2 := by exact_mod_cast a.2.2.2
  have lt : k < d := lt_of_not_ge fun g =>
    l.not_ge ((Nat.pow_le_pow_left g 2).trans e.1)
  exact u.not_ge (e.2.trans (Nat.pow_le_pow_left (by omega) 2))

def Interval (lo hi : ℕ) := ∀ m, lo ≤ m → m < hi → CheckedAt m

theorem Interval.join {lo mid hi : ℕ} (l : Interval lo mid) (r : Interval mid hi) :
    Interval lo hi := by
  intro m a b
  rcases lt_or_ge m mid with h|h
  · exact l m a h
  exact r m h b

def covers (lo hi : ℕ) (ms : List ℕ) :=
  (List.range' lo (hi-lo)).all fun m => noCase m || ms.contains m

theorem interval_of_checked {ms : List ℕ} (lo hi : ℕ) (h : Checked ms)
    (g : covers lo hi ms = true) : Interval lo hi := by
  intro m hm hl d a
  have he := List.all_eq_true.mp g m (List.mem_range'_1.mpr ⟨hm,by omega⟩)
  rcases Bool.or_eq_true_iff.mp he with z|z
  · exact False.elim (excluded a z)
  exact h m (List.contains_iff_mem.mp z) d a

theorem small_shift {m d : ℕ} (z : Strip d m) (h₀ : h d m = 0) : CheckedAt m := by
  intro e a
  rw [show e = d from Int.ofNat_injective (a.unique z)]
  exact Direct.zero_upper z h₀

theorem shifted_seven : Checked [6,12,18,24,30,43,49] := by
  refine Checked.cons (small_shift (d := 19) ?_ ?_) (Checked.cons
    (small_shift (d := 38) ?_ ?_) (Checked.cons (small_shift (d := 57) ?_ ?_)
    (Checked.cons (small_shift (d := 76) ?_ ?_) (Checked.cons (small_shift (d := 95) ?_ ?_)
    (Checked.cons (small_shift (d := 136) ?_ ?_) (Checked.cons
    (small_shift (d := 155) ?_ ?_) Checked.nil))))))
  all_goals try unfold Strip
  all_goals decide +kernel

end
end EPI.Roster.Five
