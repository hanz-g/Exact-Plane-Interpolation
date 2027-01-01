import Mathlib.RingTheory.PowerSeries.Expand

/-! Exact coefficient splitting for ramification t=s^m of the actual
ordinary power-series trait. These are the residue classes of the old
parameter ring under the actual official expand morphism. The finite
sum is bijective with explicit coefficient extraction; there is no
completion or convergence premise. This is an actual finite basis
precursor to identifying the ramified node ring with the trait
base change. -/
namespace EPI.Incidence.Coble.OrdinarySubdivision
noncomputable section
set_option autoImplicit false
open scoped BigOperators
universe u
variable {K : Type u} [CommRing K]

def ramifiedResidueSeries {m : ℕ} (i : Fin m) (s : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk (fun q => PowerSeries.coeff (m*q+i.val) s)

theorem actual_ramified_series_single_coefficient (m : ℕ) (hm : m ≠ 0)
    (i j : Fin m) (q : ℕ) (s : PowerSeries K) :
    PowerSeries.coeff (m*q+i.val)
      (PowerSeries.expand m hm s * PowerSeries.X^j.val) =
      if i = j then PowerSeries.coeff q s else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,PowerSeries.coeff_mul_X_pow,PowerSeries.coeff_expand_mul]
  · rw [ite_eq_right hij,PowerSeries.coeff_mul_X_pow']
    by_cases hle : j.val ≤ m*q+i.val
    · rw [ite_eq_left hle]
      have hn : ¬m ∣ m*q+i.val-j.val := by
        intro h
        obtain ⟨r,hr⟩ := h
        have he : m*q+i.val = m*r+j.val :=
          (Nat.sub_add_cancel hle).symm.trans (congrArg (fun x : ℕ => x+j.val) hr)
        have he' : i.val = j.val := by
          simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using
            congrArg (fun x : ℕ => x%m) he
        exact hij (Fin.ext he')
      exact PowerSeries.coeff_expand_of_not_dvd m hm s hn
    · rw [ite_eq_right hle]

theorem actual_ramified_series_sum_coefficient (m : ℕ) (hm : m ≠ 0)
    (s : Fin m → PowerSeries K) (i : Fin m) (q : ℕ) :
    PowerSeries.coeff (m*q+i.val)
      (∑ j : Fin m, PowerSeries.expand m hm (s j) * PowerSeries.X^j.val) =
      PowerSeries.coeff q (s i) := by
  rw [map_sum,Finset.sum_eq_single i]
  · rw [actual_ramified_series_single_coefficient,ite_eq_left rfl]
  · intro j _ h
    rw [actual_ramified_series_single_coefficient,ite_eq_right (Ne.symm h)]
  · intro h
    exact (h (Finset.mem_univ i)).elim

theorem actual_ramified_series_decomposition (m : ℕ) (hm : m ≠ 0)
    (s : PowerSeries K) :
    (∑ j : Fin m, PowerSeries.expand m hm (ramifiedResidueSeries j s) * PowerSeries.X^j.val) = s := by
  apply PowerSeries.ext
  intro n
  let i : Fin m := ⟨n%m,Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
  have hn : m*(n/m)+i.val = n := Nat.div_add_mod n m
  have hr := actual_ramified_series_sum_coefficient m hm
    (fun j => ramifiedResidueSeries j s) i (n/m)
  have hq : PowerSeries.coeff (n/m) (ramifiedResidueSeries i s) =
      PowerSeries.coeff (m*(n/m)+i.val) s := PowerSeries.coeff_mk _ _
  exact (congrArg (fun l : ℕ => PowerSeries.coeff l
    (∑ j : Fin m, PowerSeries.expand m hm (ramifiedResidueSeries j s)*PowerSeries.X^j.val)) hn).symm.trans
    (hr.trans (hq.trans (congrArg (fun l : ℕ => PowerSeries.coeff l s) hn)))

theorem actual_ramified_series_decomposition_bijective (m : ℕ) (hm : m ≠ 0) :
    Function.Bijective (fun s : Fin m → PowerSeries K =>
      ∑ j : Fin m, PowerSeries.expand m hm (s j) * PowerSeries.X^j.val) := by
  constructor
  · intro s t h
    funext i
    apply PowerSeries.ext
    intro q
    have hq := congrArg (fun u : PowerSeries K => PowerSeries.coeff (m*q+i.val) u) h
    exact (actual_ramified_series_sum_coefficient m hm s i q).symm.trans
      (hq.trans (actual_ramified_series_sum_coefficient m hm t i q))
  · intro s
    exact ⟨fun i => ramifiedResidueSeries i s,actual_ramified_series_decomposition m hm s⟩

end
end EPI.Incidence.Coble.OrdinarySubdivision
