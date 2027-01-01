import EPI.CriticalTests
import EPI.GenericOrder
import BiranIISeamDist

/-! I, Proposition 9.1. The two critical degrees belong to the
bounded strip for every nonzero order vector. They suffice over
different fields or configurations and there is only one when square. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t : ℕ} {w y : ι → ℝ} {U : Set (ι → ℝ)}

variable {k : ℕ}

def upperAt (m : ι → ℕ) (d : ℕ) : Prop :=
  genericDim m (d+1) ≤ tri (d+1) - jetLength m

theorem critical_pair (e : ∃ i, 0 < m i) (c : critical (jetLength m) k) :
    CriticalPrime m k ↔ upperAt m (k-1) ∧ (tri k < jetLength m → upperAt m k) := by
  have g := critical_positive e c
  have l (j : ℕ) : PrimeTest m j ↔ genericDim m j ≤ tri j - jetLength m := by
    rw [← genericDim_eq_iff]
    exact ⟨Eq.le,fun h => le_antisymm h (expected_le _ _)⟩
  simp only [CriticalPrime,upperAt,Nat.sub_add_cancel (show 1 ≤ k from g),l]

theorem critical_interval [Nonempty ι] (e : ∃ i, 0 < m i)
    (c : critical (jetLength m) k) (a : d = k-1 ∨ d = k) :
    -2 < (d:ℝ)-radius (realOrders m) ∧
      (d:ℝ)-radius (realOrders m) ≤ (Real.sqrt (Fintype.card ι)-1)/2 := by
  have l := critical_left m c
  have b := critical_right m c
  unfold seamError at b
  rcases a with rfl|rfl
  · rw [Nat.cast_sub (show 1 ≤ k from critical_positive e c),Nat.cast_one]
    constructor <;> linarith
  constructor <;> linarith

theorem strip_to_critical {n : Fin 10 → ℕ} (e : ∃ i, 0 < n i)
    (c : critical (jetLength n) k)
    (a : ∀ d : ℕ, |(d:ℝ)-radius (realOrders n)| < 2 → upperAt n d) :
    CriticalPrime n k := by
  have v (d) (g : d = k-1 ∨ d = k) : upperAt n d := by
    obtain ⟨j,l⟩ := critical_interval e c g
    rw [Fintype.card_fin,Nat.cast_ofNat] at l
    apply a d
    exact abs_lt.mpr ⟨j,by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]⟩
  exact (critical_pair e c).mpr ⟨v _ (Or.inl rfl),fun _ => v _ (Or.inr rfl)⟩

theorem strip_to_all [CharZero K] {n : Fin 10 → ℕ} (e : ∃ i, 0 < n i)
    (a : ∀ d : ℕ, |(d:ℝ)-radius (realOrders n)| < 2 → upperAt n d) :
    principalGood (fun p : Fin 10 → K × K => Function.Injective p ∧ ∀ D, planeExact n p D) ∧
      ∀ D, genericExact K n D := by
  obtain ⟨k,c⟩ := critical_exists (jetLength n)
  have h := strip_to_critical e c a
  exact ⟨critical_principal c h,generic_all_cutoffs c h⟩

end
end EPI.Directional
