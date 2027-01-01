import EPIEllipticBinaryLeadingWindow

/-! Only one moment per candidate frequency is needed for separation. -/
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

theorem on_finset [CharZero K] {s : Finset ℤ} (N : ℤ) (u : ℤ → K)
    (cut : ∀ d, u d ≠ 0 → d ∈ s)
    (z : ∀ k : ℕ, k < s.card → HasSum (fun i : ℤ => ((i+N:ℤ):K)^k * u i) 0) :
    ∀ d, u d = 0 := by
  intro d
  by_cases b : d ∈ s
  · apply eliminate_through N d (s.erase d) (Finset.notMem_erase _ _) u
    · intro i a f
      by_contra w
      exact f (Finset.mem_erase.mpr ⟨a,cut i w⟩)
    exact fun k l => z k (l.trans_lt (Finset.card_erase_lt_of_mem b))
  exact Classical.byContradiction fun w => b (cut d w)

end
end EPI.Elliptic.Binary
