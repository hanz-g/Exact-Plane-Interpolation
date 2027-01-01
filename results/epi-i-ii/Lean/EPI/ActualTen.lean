import EPI.BoundedSections
import EPI.TenSmall

/-! Transport all finite witnesses to the degree filtration on the affine
multi-marked Rees scheme, keeping the same ordered points throughout. -/
namespace EPI.MarkedCenter
open BiranII EPI.ChartExtension Module
noncomputable section
set_option autoImplicit false
variable (K : Type*) [Field K] [CharZero K]

theorem ten_one_open :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      ∀ m : ℕ, m ≤ 12 → ∀ D : ℕ,
        letI := SheafSection.scalars (sheaf (fun _ => m) p) (coefficient (center p)) K
        finrank K (boundedSections (fun _ => m) p D) = tri (D+1) - 10 * tri m := by
  obtain ⟨P,hP,he⟩ := TenSmall.one_open K
  refine ⟨P,hP,fun p hp => ⟨(he p hp).1, fun m hm D => ?_⟩⟩
  exact (bounded_dimension (fun _ => m) p D (he p hp).1).trans
    ((he p hp).2 m hm D).1

end
end EPI.MarkedCenter
