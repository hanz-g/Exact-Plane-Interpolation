import EPI.CubicFamily
import EPI.ActualTen
import EPI.TenBlocks

/-! A uniform interface for increasing the certified range without
changing the geometric or interpolation arguments. -/
namespace EPI.Ten
open BiranII Module EPIShared.ActualAtSitesMatrix
open EPI.ChartExtension EPI.MarkedCenter
noncomputable section
set_option autoImplicit false

def Verified (N : ℕ) : Prop :=
  ∀ m, m ≤ N → ∀ d, PrimeTest (fun _ : Fin 10 => m) d

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem start : Verified 12 :=
  fun m hm d => primeTest_of_planeExact (TenSmall.modular m hm d)

variable {N : ℕ}

theorem Verified.add (v : Verified N)
    {L : Type*} [Field L] {z : Fin 10 → L × L}
    (h : ∀ d, planeExact (fun _ => N+1) z d) : Verified (N+1) := by
  intro m hm d
  rcases hm.eq_or_lt with rfl|lt
  · exact primeTest_of_planeExact (h d)
  · exact v m (by omega) d

def Range (N m D : ℕ) := m ≤ N ∨ D ≤ 3*m ∨ 10*m ≤ 3*D

variable (K : Type*) [Field K] [CharZero K]

theorem Verified.generic (v : Verified N) {m : ℕ} (hm : m ≤ N) (d : ℕ) :
    genericExact K (fun _ : Fin 10 => m) d :=
  (genericExact_iff_primeTest _ _).mpr (v m hm d)

theorem Verified.open_set (v : Verified N) :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      ∀ m, m ≤ N → ∀ d, planeExact (fun _ => m) p d := by
  have each (m : ℕ) (hm : m ≤ N) :
      principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
        ∀ d, planeExact (fun _ => m) p d := by
    obtain ⟨j,hj⟩ := critical_exists (jetLength (fun _ : Fin 10 => m))
    exact critical_principal hj ⟨v m hm j,fun _ => v m hm (j+1)⟩
  induction N with
  | zero =>
    obtain ⟨P,hP,h⟩ := each 0 le_rfl
    exact ⟨P,hP,fun p hp => ⟨(h p hp).1,fun m hm => by
      obtain rfl := Nat.eq_zero_of_le_zero hm
      exact (h p hp).2⟩⟩
  | succ n ih =>
    have g := ih (fun m hm => v m (by omega)) (fun m hm => each m (by omega))
    obtain ⟨P,hP,h⟩ := common_open g (each (n+1) le_rfl)
    refine ⟨P,hP,fun p hp => ⟨(h p hp).1.1,fun m hm => ?_⟩⟩
    rcases hm.eq_or_lt with rfl|lt
    · exact (h p hp).2.2
    · exact (h p hp).1.2 m (by omega)

theorem Verified.in_range (v : Verified N) {m D : ℕ} (h : Range N m D) :
    genericExact K (fun _ : Fin 10 => m) (D+1) := by
  rcases h with a|b
  · exact v.generic K a _
  · exact Cubic.ten_generic K (.inr b)

theorem Verified.simultaneous [Uncountable K] (v : Verified N) :
    ∃ p : Fin 10 → K × K, Function.Injective p ∧
      (∀ m D : ℕ, Range N m D →
        (letI := SheafSection.scalars (sheaf (fun _ => m) p) (coefficient (center p)) K
         finrank K (boundedSections (fun _ => m) p D) = tri (D+1) - 10*tri m) ∧
        ((2*D+3)^2 + 9 = 10*(2*m+1)^2 → Function.Bijective (atSites (fun _ => m) p (D+1)))) ∧
      (∀ m r : ℕ, 1 ≤ r → r ≤ 3 → r ≤ m → ∀ D,
        planeDim (Cubic.almost m r) p (D+1) = tri (D+1) - (tri r + 9*tri m)) := by
  obtain ⟨p,hp,he⟩ := all_generic (K := K) (ι := Fin 10)
  refine ⟨p,hp,fun m D h => ?_,fun m r hr hs ht D => ?_⟩
  · have hx := he _ _ (v.in_range K h)
    refine ⟨(bounded_dimension _ _ _ hp).trans ?_,fun e => bijective_of_square hx ?_⟩
    · rw [← TenSmall.length_eq]
      exact hx
    · rw [TenSmall.length_eq]
      nlinarith [tri_double (D+1),tri_double m]
  · rw [← Cubic.almost_length]
    exact he _ _ (Cubic.almost_all K hr hs ht D)

theorem Verified.hundred (v : Verified N) {m : ℕ} (hm : m ≤ N)
    (hs : 10 * tri m ≤ tri N) (d : ℕ) :
    genericExact K (fun _ : Fin 100 => m) d := by
  obtain ⟨k,hk⟩ := critical_exists (10 * tri m)
  have le : k ≤ N := by
    by_contra! h
    exact (tri_mono (Nat.succ_le_of_lt h)).not_gt
      (by rw [tri_step]; have := hk.1.trans hs;omega)
  apply Blocks.replicate 10 10 m d k hk ⟨v m hm k,fun _ => v m hm (k+1)⟩ (v.generic K le d)
  intro lt
  apply v.generic K
  by_contra! h
  exact lt.not_ge (hs.trans (tri_mono (by omega)))

end
end EPI.Ten
