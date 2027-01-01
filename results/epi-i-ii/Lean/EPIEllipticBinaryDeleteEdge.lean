import EPIEllipticBinaryReflectedMoments

/-! Deleting the positive endpoint of an even strip leaves at most h/2 frequencies of either parity. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}
variable {k : ℕ} {u : ℤ → K}

theorem without_top (N : ℤ) (j m : ℕ) :
    ((closedStrip (2*m) N j).erase (m:ℤ)).card ≤ m := by
  nth_rw 3 [← Finset.card_range m]
  apply Finset.card_le_card_of_injOn (fun v : ℤ => (v+m).toNat/2)
  · intro v hv
    obtain ⟨a,b⟩ := Finset.mem_erase.mp hv
    have u := (closed_mem j).mp b
    apply Finset.mem_range.mpr
    dsimp only
    omega
  intro u hu v hv hz
  have a := (closed_mem j).mp (Finset.mem_erase.mp hu).2
  have b := (closed_mem j).mp (Finset.mem_erase.mp hv).2
  dsimp only at hz
  rw [Int.even_iff] at a b
  omega

theorem Silent.top_unique [CharZero K] (w : Silent N m u) (j : ℕ)
    (cut : ∀ v, u v ≠ 0 → v ∈ closedStrip (2*m) N j)
    (z : u m = 0) : ∀ v, u v = 0 := by
  apply on_finset (s:=(closedStrip (2*m) N j).erase (m:ℤ)) N u
  · intro v b
    exact Finset.mem_erase.mpr ⟨fun e => b (e ▸ z),cut v b⟩
  exact fun k l => w k (l.trans_le (without_top N j m))

end
end EPI.Elliptic.Binary
