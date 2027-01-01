import EPI.EdgeVanishing
import EPI.PlaneProduct

/-! Strict weighted estimate on one very general ordered marking, including
the equality case of the rational slope. -/
namespace EPI.PlaneProduct
open EPI.PolynomialJet EPIOneMarkedRees MvPolynomial BiranII Module
open EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false

variable {d : ℕ}

theorem weighted_closed (n : Fin 10 → ℕ) (nz : ∑ i, n i ≠ 0)
    (h : 721*d ≤ 228 * ∑ i, n i) : genericDim n (d+1) = 0 := by
  by_contra! g
  have p := symmetrize (Nat.pos_of_ne_zero g)
  rw [Fintype.card_fin,Roster.Edge.closed_dimension nz (by omega)] at p
  exact (Nat.lt_irrefl 0) p

variable (K : Type*) [Field K] [CharZero K]

theorem closed_open (n : Fin 10 → ℕ) (nz : ∑ i, n i ≠ 0)
    (h : 721*d ≤ 228 * ∑ i, n i) :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      Function.Injective (atSites n p (d+1)) := by
  obtain ⟨P,hP,e⟩ := minimum_single (K := K) n (d+1)
  exact ⟨P,hP,fun p hp => ⟨(e p hp).1,(space_empty _ _ _).mp
    ((e p hp).2.trans (weighted_closed _ nz h))⟩⟩

theorem strict_common [Uncountable K] :
    ∃ p : Fin 10 → K × K, Function.Injective p ∧
      ∀ n : Fin 10 → ℕ, ∀ d : ℕ, ∑ i, n i ≠ 0 → 721*d ≤ 228 * ∑ i, n i →
        Function.Injective (atSites n p (d+1)) := by
  obtain ⟨p,hp,e⟩ := minimum_all (ι := Fin 10) (K := K)
  exact ⟨p,hp,fun n d nz gap => (space_empty _ _ _).mp
    ((e n (d+1)).trans (weighted_closed _ nz gap))⟩

theorem strict_bound [Uncountable K] :
    ∃ p : Fin 10 → K × K, Function.Injective p ∧
      ∀ (n : Fin 10 → ℕ) (f : R K), f ≠ 0 → (∀ i, f ∈ markedIdeal (p i) ^ n i) →
        (f.totalDegree ≠ 0 ∨ ∑ i, n i ≠ 0) → 228 * ∑ i, n i < 721*f.totalDegree := by
  obtain ⟨p,hp,e⟩ := strict_common K
  refine ⟨p,hp,fun n f hf h nz => ?_⟩
  by_contra! gap
  have s := (pos_iff (n := n) (p := p) (d := f.totalDegree)).mpr
    ⟨f,(mem_system _ _ _ _).mpr ⟨le_rfl,h⟩,hf⟩
  exact s.ne' ((space_empty _ _ _).mpr (e n _ (by omega) gap))

end
end EPI.PlaneProduct
