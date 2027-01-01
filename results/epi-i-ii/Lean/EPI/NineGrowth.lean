import EPI.TenExt

/-! Iterating the plane block theorem with the unrestricted nine-point
theorem. One copy for each outer label, at arbitrary scale. -/
namespace EPI.Blocks
open BiranII EPIShared.ActualAtSitesMatrix EPI.Cubic
noncomputable section
set_option autoImplicit false

variable {α : Type*} [Fintype α]

def ExactAll (n : α → ℕ) := ∀ d, PrimeTest n d
def AllOrders (r : ℕ) := ∀ m, ExactAll (fun _ : Fin r => m)

theorem zero_test (n : α → ℕ) : PrimeTest n 0 := by
  let p : α → ℚ × ℚ := fun _ => (0,0)
  have inj : Function.Injective (atSites n p 0) := by
    intro x y _
    funext i
    exact Fin.elim0 i
  exact primeTest_of_planeExact (planeExact_of_injective inj (Nat.zero_le _))

theorem ExactAll.open_set {n : α → ℕ} (v : ExactAll n) (K : Type*) [Field K] [CharZero K] :
    principalGood fun p : α → K × K => Function.Injective p ∧ ∀ d, planeExact n p d := by
  obtain ⟨k,hk⟩ := critical_exists (jetLength n)
  exact critical_principal hk ⟨v k,fun _ => v (k+1)⟩

theorem nine : AllOrders 9 := by
  intro m d
  cases d with
  | zero => exact zero_test _
  | succ D => exact primeTest_of_planeExact (nine_all ℚ m D)

theorem almost_orders {m r : ℕ} (hr : 1 ≤ r) (h : r ≤ 3) (hl : r ≤ m) :
    ExactAll (almost m r) := by
  intro d
  cases d with
  | zero => exact zero_test _
  | succ D => exact (genericExact_iff_primeTest _ _).mp (almost_all ℚ hr h hl D)

variable {r s m : ℕ}

theorem AllOrders.copies (a : AllOrders r) {n : α → ℕ} (hn : ExactAll n) :
    ExactAll (allOrders (J := fun _ : Fin r => α) (fun _ => n)) := by
  obtain ⟨k,hk⟩ := critical_exists (jetLength n)
  intro d
  rw [← genericExact_iff_primeTest (K := ℚ)]
  exact uniform_blocks n d k hk ⟨hn k,fun _ => hn (k+1)⟩
    ((genericExact_iff_primeTest _ _).mpr (a k d))
    (fun _ => (genericExact_iff_primeTest _ _).mpr (a (k+1) d))

theorem AllOrders.scale (a : AllOrders r) (h : ExactAll (fun _ : Fin s => m)) :
    ExactAll (fun _ : Fin (r*s) => m) := by
  obtain ⟨k,hk⟩ := critical_exists (s*tri m)
  intro d
  rw [← genericExact_iff_primeTest (K := ℚ)]
  exact replicate r s m d k hk ⟨h k,fun _ => h (k+1)⟩
    ((genericExact_iff_primeTest _ _).mpr (a k d))
    (fun _ => (genericExact_iff_primeTest _ _).mpr (a (k+1) d))

theorem AllOrders.mul (a : AllOrders r) (b : AllOrders s) : AllOrders (r*s) :=
  fun m => a.scale (b m)

theorem AllOrders.nine_pow (a : AllOrders s) (j : ℕ) : AllOrders (9^j*s) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ',mul_assoc];exact nine.mul ih

theorem powers (j : ℕ) : AllOrders (9^(j+1)) := by
  rw [pow_succ]
  exact nine.nine_pow j

theorem scaled (h : ExactAll (fun _ : Fin s => m)) (j : ℕ) :
    ExactAll (fun _ : Fin (9^j*s) => m) := by
  induction j with
  | zero => rw [pow_zero,one_mul];exact h
  | succ j ih => rw [pow_succ',mul_assoc];exact nine.scale ih

theorem common (K : Type*) [Field K] [CharZero K] [Uncountable K] :
    ∃ p : α → K × K, Function.Injective p ∧
      ∀ n, ExactAll n → ∀ d, planeExact n p d := by
  obtain ⟨p,hp,he⟩ := common_marking_iff_primeTest (ι := α) (K := K)
  exact ⟨p,hp,fun n h d => (he n d).mpr (h d)⟩

theorem all_powers (K : Type*) [Field K] [CharZero K] [Uncountable K] (j : ℕ) :
    ∃ p : Fin (9^(j+1)) → K × K, Function.Injective p ∧
      ∀ m d, planeDim (fun _ => m) p d = tri d - 9^(j+1)*tri m := by
  obtain ⟨p,hp,he⟩ := common (α := Fin (9^(j+1))) K
  refine ⟨p,hp,fun m d => ?_⟩
  simpa [planeExact,jetLength] using he _ (powers j m) d

end
end EPI.Blocks
