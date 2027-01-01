import EPI.CornerCertificates
import EPI.TenSmall

/-! All labels with the same inner system require only the two extreme
outer corners. The upper corner is absent when the inner length is square. -/
namespace EPI.Blocks
open BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι α : Type*} [Fintype ι] [Fintype α] {K : Type*} [Field K] [CharZero K]

theorem uniform_blocks (m : α → ℕ) (d k : ℕ) (hk : critical (jetLength m) k)
    (hinner : CriticalPrime m k) (lo : genericExact K (fun _ : ι => k) d)
    (up : tri k < jetLength m → genericExact K (fun _ : ι => k+1) d) :
    genericExact K (allOrders (J := fun _ => α) (fun _ : ι => m)) d := by
  classical
  apply prime_blocks (fun _ => ()) (fun _ => k) _ d K (fun _ => hk)
    (fun _ => hinner) (fun _ _ _ => rfl)
  intro s hs
  by_cases h : () ∈ s
  · obtain ⟨i,hi,_⟩ := (mem_active _ _ _ _).mp (hs h)
    have e : raised (fun _ : ι => k) (lift (fun _ => ()) s) = fun _ => k+1 := by
      funext i
      simp [raised,mem_lift,h]
    rw [e]
    exact (genericExact_iff_primeTest _ _).mp (up hi)
  · have e : raised (fun _ : ι => k) (lift (fun _ => ()) s) = fun _ => k := by
      funext i
      simp [raised,mem_lift,h]
    rw [e]
    exact (genericExact_iff_primeTest _ _).mp lo

theorem replicate (r s m d k : ℕ) (hk : critical (s * tri m) k)
    (hinner : CriticalPrime (fun _ : Fin s => m) k)
    (lo : genericExact K (fun _ : Fin r => k) d)
    (up : tri k < s * tri m → genericExact K (fun _ : Fin r => k+1) d) :
    genericExact K (fun _ : Fin (r*s) => m) d := by
  have e : jetLength (fun _ : Fin s => m) = s * tri m := by simp [jetLength]
  rw [← e] at hk up
  let f : Fin (r*s) ≃ (Σ _ : Fin r, Fin s) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma])
  have g := uniform_blocks (ι := Fin r) (K := K) (fun _ : Fin s => m) d k hk hinner lo up
  have a := rename_exact f (fun _ => m) g
  exact a

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem replicate_ten (r m d k : ℕ) (hm : m ≤ 12) (hk : critical (10 * tri m) k)
    (lo : genericExact K (fun _ : Fin r => k) d)
    (up : tri k < 10 * tri m → genericExact K (fun _ : Fin r => k+1) d) :
    genericExact K (fun _ : Fin (r*10) => m) d :=
  replicate r 10 m d k hk
    ⟨primeTest_of_planeExact (TenSmall.modular m hm k),
      fun _ => primeTest_of_planeExact (TenSmall.modular m hm (k+1))⟩ lo up

theorem repeat_twenty (r d : ℕ)
    (lo : genericExact K (fun _ : Fin r => 20) d) :
    genericExact K (fun _ : Fin (r*10) => 6) d :=
  replicate_ten r 6 d 20 (by decide) (by unfold critical;decide) lo
    (fun h => False.elim ((by decide : ¬tri 20 < 10 * tri 6) h))

theorem repeat_thirtynine (r d : ℕ)
    (lo : genericExact K (fun _ : Fin r => 39) d) :
    genericExact K (fun _ : Fin (r*10) => 12) d :=
  replicate_ten r 12 d 39 (by decide) (by unfold critical;decide) lo
    (fun h => False.elim ((by decide : ¬tri 39 < 10 * tri 12) h))

theorem hundred (K : Type*) [Field K] [CharZero K] (m : ℕ) (hm : m ≤ 3) (d : ℕ) :
    genericExact K (fun _ : Fin 100 => m) d := by
  obtain ⟨k,hk⟩ := critical_exists (10 * tri m)
  have le : k < 12 := by
    by_contra! h
    exact (by decide : ¬tri 12 ≤ 10 * tri 3)
      ((tri_mono h).trans (hk.1.trans (Nat.mul_le_mul_left _ (tri_mono hm))))
  exact replicate_ten 10 m d k (by omega) hk (TenSmall.all_generic K k le.le d)
    (fun _ => TenSmall.all_generic K (k+1) le d)

end
end EPI.Blocks
