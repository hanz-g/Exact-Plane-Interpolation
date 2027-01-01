import EPI.QuartetSystem
import EPI.FiniteCopies

/-! Multiplicative closure for point counts, using the four-point pencil. -/
namespace EPI.Blocks
open BiranII EPIShared.ActualAtSitesMatrix Module
noncomputable section
set_option autoImplicit false

theorem four : AllOrders 4 := by
  have h : Quartet.General ((0,0) : ℚ × ℚ) (1,0) (0,1) (1,1) := by
    constructor <;> norm_num [PlaneLine.area]
  exact fun m k => primeTest_of_planeExact (Quartet.all_degrees h m k)

variable {r s m : ℕ} {α : Type*} [Fintype α] {n : α → ℕ}

theorem smooth_scale (v : ExactAll (fun _ : Fin s => m)) (i j : ℕ) :
    ExactAll (fun _ : Fin (4^i*(9^j*s)) => m) := by
  induction i with
  | zero => rw [pow_zero,one_mul];exact scaled v j
  | succ i ih => rw [pow_succ',mul_assoc];exact four.scale ih

theorem powers_mixed (i j : ℕ) (h : 0 < i+j) : AllOrders (4^i*9^j) := by
  cases i with
  | zero =>
    rw [pow_zero,one_mul]
    cases j with
    | zero => omega
    | succ j => exact powers j
  | succ i =>
    intro m
    rw [pow_succ,mul_assoc,mul_comm 4]
    exact smooth_scale (four m) i j

theorem smooth_copies (v : ExactAll (copies r n)) (i j : ℕ) :
    ExactAll (copies (4^i*(9^j*r)) n) := by
  induction i with
  | zero => rw [pow_zero,one_mul];exact scaled_copies v j
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact combine_copies (four.copies ih)

theorem smooth_pattern {N : ℕ} (w : Ten.Verified N) (v : ExactAll n) (r i j : ℕ)
    (size : 10^r * jetLength n ≤ tri N) :
    ExactAll (copies (4^i*(9^j*10^(r+1))) n) :=
  smooth_copies (ten_copies w v r size) i j

theorem mixed_family {N : ℕ} (v : Ten.Verified N) (r i j : ℕ) (size : 10^r * tri m ≤ tri N) :
    ExactAll (fun _ : Fin (4^i*(9^j*10^(r+1))) => m) :=
  smooth_scale (decimal v r size) i j

theorem simultaneous (K : Type*) [Field K] [CharZero K] [Uncountable K] (i j : ℕ)
    (h : 0 < i+j) :
    ∃ p : Fin (4^i*9^j) → K × K, Function.Injective p ∧
      ∀ m d, planeDim (fun _ => m) p d = tri d - 4^i*9^j*tri m := by
  obtain ⟨p,hp,he⟩ := common (α := Fin (4^i*9^j)) K
  refine ⟨p,hp,fun m d => ?_⟩
  simpa [planeExact,jetLength] using he _ (powers_mixed i j h m) d

end
end EPI.Blocks
