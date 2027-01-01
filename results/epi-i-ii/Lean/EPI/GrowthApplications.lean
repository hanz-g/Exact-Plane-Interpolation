import EPI.NineGrowth
import EPI.RayJet

/-! Families obtained by iterating either nine or ten identical blocks. -/
namespace EPI.Blocks
open BiranII EPIShared.ActualAtSitesMatrix EPI.Cubic
noncomputable section
set_option autoImplicit false
variable {N m r : ℕ}

theorem hundreds (v : Ten.Verified N) (hm : m ≤ N) (hs : 10*tri m ≤ tri N) :
    ExactAll (fun _ : Fin 100 => m) :=
  fun d => (genericExact_iff_primeTest _ _).mp (v.hundred ℚ hm hs d)

theorem hundreds_scaled (v : Ten.Verified N) (hm : m ≤ N) (hs : 10*tri m ≤ tri N)
    (j : ℕ) : ExactAll (fun _ : Fin (9^j*100) => m) :=
  scaled (hundreds v hm hs) j

theorem tens_scaled (v : Ten.Verified N) (hm : m ≤ N)
    (j : ℕ) : ExactAll (fun _ : Fin (9^j*10) => m) :=
  scaled (v m hm) j

abbrev cluster (j m r : ℕ) :=
  allOrders (J := fun _ : Fin (9^(j+1)) => Fin 10) (fun _ => almost m r)

theorem clusters (j : ℕ) (hr : 1 ≤ r) (hs : r ≤ 3) (hl : r ≤ m) :
    ExactAll (cluster j m r) :=
  (powers j).copies (almost_orders hr hs hl)

theorem clusters_common (j : ℕ) (K : Type*) [Field K] [CharZero K] [Uncountable K] :
    ∃ p : (Σ _ : Fin (9^(j+1)), Fin 10) → K × K, Function.Injective p ∧
      ∀ m r, 1 ≤ r → r ≤ 3 → r ≤ m → ∀ d,
        planeDim (cluster j m r) p d = tri d - 9^(j+1)*(tri r+9*tri m) := by
  obtain ⟨p,hp,he⟩ := common (α := Σ _ : Fin (9^(j+1)), Fin 10) K
  refine ⟨p,hp,fun m r hr hs hl d => ?_⟩
  have a := he _ (clusters j hr hs hl) d
  rw [planeExact,cluster,length_sigma] at a
  simpa only [almost_length,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] using a

end
end EPI.Blocks
