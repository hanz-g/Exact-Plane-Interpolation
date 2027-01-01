import EPIEllipticBinaryFiniteMoments

/-! In one component, the closed central interval has at most floor(h/2)+1 permitted frequencies. -/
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

def closedStrip (h N : ℤ) (i : ℕ) :=
  (Finset.Icc (-(h/2)) (h/2)).filter (fun d => Even (d+N-i))

theorem closed_mem (i : ℕ) :
    v ∈ closedStrip h N i ↔ (-h ≤ 2*v ∧ 2*v ≤ h) ∧ Even (v+N-i) := by
  simp only [closedStrip,Finset.mem_filter,Finset.mem_Icc]
  exact and_congr (by omega) Iff.rfl

theorem closed_card (h N : ℤ) (i : ℕ) :
    (closedStrip h N i).card ≤ h.toNat / 2 + 1 := by
  rw [← Finset.card_range (h.toNat / 2 + 1)]
  apply Finset.card_le_card_of_injOn (fun v => (v+h/2).toNat/2)
  · intro v hv
    have u := (closed_mem i).mp hv
    apply Finset.mem_range.mpr
    dsimp only
    omega
  intro u hu v hv hz
  have a := (closed_mem i).mp hu
  have b := (closed_mem i).mp hv
  dsimp only at hz
  rw [Int.even_iff] at a b
  omega

end
end EPI.Elliptic.Binary
