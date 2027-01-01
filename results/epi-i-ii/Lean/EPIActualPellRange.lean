import EPI.Uniform8183
import EPI.GeneralTen

/-! The unbounded rational cones and the finite interval cover more
consecutive orders than the stored certificates. There is no additional
rank computation in this step. -/
namespace EPI.Ten
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Sextic EPI.TenSmall EPI.Roster EPI.Roster.Direct
noncomputable section
set_option autoImplicit false

def PellRange (m d : ℕ) := m ≤ 8188 ∨ 721*d ≤ 2280*m ∨ 721*m+38 ≤ 228*d

theorem prime_of_cones {m d : ℕ}
    (h : m ≤ 8183 ∨ 721*d ≤ 2280*m ∨ 721*m+38 ≤ 228*d) :
    PrimeTest (fun _ : Fin 10 => m) (d+1) := by
  by_cases b : m ≤ 8183
  · exact Uniform.certified8183 m b _
  apply (genericDim_eq_iff _ _).mp
  change genericDim (orders m) (d+1) = tri (d+1) - jetLength (orders m)
  rw [length_eq,← χ_pospart]
  rcases h.resolve_left b with l|u
  · exact le_antisymm ((Edge.closed_dimension (by omega) l).le.trans (Nat.zero_le _))
      (ten_lower d m)
  exact Upper.cone u

theorem certified8188 : Verified 8188 := by
  intro m hm d
  cases d with
  | zero =>
    apply (genericDim_eq_iff _ _).mp
    simp [genericDim,tri]
  | succ d =>
    apply prime_of_cones
    by_cases h : m ≤ 8183
    · exact .inl h
    interval_cases m <;> omega

theorem generic_of_pell_range (k : Type*) [Field k] [CharZero k] {m d : ℕ}
    (h : PellRange m d) : genericExact k (fun _ : Fin 10 => m) (d+1) := by
  rcases h with h|h
  · exact certified8188.generic k h _
  exact (genericExact_iff_primeTest _ _).mpr (prime_of_cones (.inr h))

theorem includes_old_range {d m : ℕ} (h : Range 8183 m d) : PellRange m d := by
  unfold Range at h
  unfold PellRange
  omega

end
end EPI.Ten
