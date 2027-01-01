import EPI.OrderDrop
import EPI.TenExt
import EPI.Ray

/-! Consequences for the labelled jet map of the ray criterion and the
verified finite tests. The large square still carries its rank hypothesis. -/
namespace EPI.Ten
open BiranII EPIShared.ActualAtSitesMatrix EPI.Sextic EPI.Orders EPI.TenSmall
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {p : Fin 10 → K × K}

theorem first_ray_iff : Function.Bijective (atSites (orders 2107) p 6664) ↔
    planeExact (orders 2107) p 6664 :=
  ⟨fun a => planeExact_of_surjective a.2,fun b =>
    bijective_of_square b (by rw [length_eq,ray_size.1,ray_size.2])⟩

theorem ray_drop (he : planeExact (orders 2107) p 6664) (i : Fin 10) :
    planeDim (lowerAt (orders 2107) i 2106) p 6664 = 2107 :=
  lower_one p i 2106 rfl (first_ray_iff.mpr he)

theorem ray_count (k : ℕ) (hk : 1 ≤ k) (he : planeExact (orders (k*2107)) p (k*6663+1)) :
    planeDim (orders (k*2107)) p (k*6663+1) = (k-1)*(1079*k-2)/2 := by
  rw [he,length_eq,count_nat k hk]

theorem original_drop (L : Type*) [Field L] [CharZero L] (i : Fin 10) :
    planeDim (lowerAt (orders 6) i 5) (atIntegers L z) 20 = 6 ∧
    planeDim (lowerAt (orders 12) i 11) (atIntegers L z) 39 = 12 := by
  constructor
  · exact lower_one _ i 5 rfl (bijective_of_square (at_original L 6 (by decide) 20)
      (by rw [length_eq];decide))
  · exact lower_one _ i 11 rfl (twelve_bijective L)

def Side (N : ℕ) (n : Fin 10 → ℕ) (d : ℕ) : Prop :=
  ∃ m ≤ N, (n ≤ orders m ∧ 10*tri m ≤ tri d) ∨ (orders m ≤ n ∧ tri d ≤ 10*tri m)

theorem side_exact {N d : ℕ} {n : Fin 10 → ℕ}
    (a : ∀ m, m ≤ N → ∀ k, planeExact (orders m) p k) (e : Side N n d) :
    planeExact n p d := by
  obtain ⟨m,hm,h⟩ := e
  have ht := a m hm d
  rcases h with ⟨le,l⟩|⟨le,l⟩
  · rw [← length_eq] at l
    exact lower_exact le p le_rfl (space_onto _ p d l ht)
  · rw [← length_eq] at l
    exact higher_exact le p le_rfl
      ((space_empty _ p d).mp (ht.trans (Nat.sub_eq_zero_of_le l)))

theorem Verified.side_open {N : ℕ} (v : Verified N) (L : Type*) [Field L] [CharZero L] :
    principalGood fun q : Fin 10 → L × L => Function.Injective q ∧
      ∀ n d, Side N n d → planeExact n q d := by
  obtain ⟨P,hP,he⟩ := v.open_set L
  exact ⟨P,hP,fun q hq => ⟨(he q hq).1,fun _ _ => side_exact (he q hq).2⟩⟩

end
end EPI.Ten
