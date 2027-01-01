import EPI.TenRange
import EPI.GrowthApplications

/-! Explicit bounds from the twenty-five certified orders. -/
namespace EPI.Ten
open BiranII EPI.Blocks Module EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false

theorem hundred_seven (m : ℕ) (hm : m ≤ 7) (j : ℕ) :
    ExactAll (fun _ : Fin (9^j*100) => m) :=
  hundreds_scaled certified (by omega)
    ((Nat.mul_le_mul_left 10 (tri_mono hm)).trans (by decide)) j

theorem ten_twentyfive (m : ℕ) (hm : m ≤ 25) (j : ℕ) :
    ExactAll (fun _ : Fin (9^j*10) => m) := tens_scaled certified hm j

variable (K : Type*) [Field K] [CharZero K]

theorem certified_open :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      ∀ m, m ≤ 25 → ∀ D,
        planeDim (fun _ => m) p (D+1) = tri (D+1) - 10 * tri m ∧
        (letI := SheafSection.scalars (sheaf (fun _ => m) p) (coefficient (center p)) K
         finrank K (boundedSections (fun _ => m) p D) = tri (D+1) - 10*tri m) := by
  obtain ⟨P,hP,he⟩ := certified.open_set K
  refine ⟨P,hP,fun p hp => ⟨(he p hp).1,fun m hm D => ?_⟩⟩
  have a := (he p hp).2 m hm (D+1)
  have b : planeDim (fun _ => m) p (D+1) = tri (D+1) - 10*tri m := by
    rw [← TenSmall.length_eq]
    exact a
  exact ⟨b,(bounded_dimension (fun _ => m) p D (he p hp).1).trans b⟩

theorem hundred_common [Uncountable K] :
    ∃ p : Fin 100 → K × K, Function.Injective p ∧
      ∀ m, m ≤ 7 → ∀ D, planeDim (fun _ => m) p (D+1) = tri (D+1) - 100 * tri m := by
  obtain ⟨p,hp,he⟩ := common (α := Fin 100) K
  refine ⟨p,hp,fun m hm D => ?_⟩
  have g : ExactAll (fun _ : Fin 100 => m) :=
    hundreds certified (by omega) ((Nat.mul_le_mul_left 10 (tri_mono hm)).trans (by decide))
  simpa [planeExact,jetLength] using he _ g (D+1)

end
end EPI.Ten
