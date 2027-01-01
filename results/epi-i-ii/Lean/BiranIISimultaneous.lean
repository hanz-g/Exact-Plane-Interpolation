import BiranIIFatOpen
import BiranIISubstitute

/-! Simultaneous substitution, including all cross-block diagonals. -/
namespace BiranII
open Module
noncomputable section
variable {K A V U ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] {J : ι → Type*}
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (n : ∀ i, J i → ℕ)

def allOrders (z : Σ i, J i) := n z.1 z.2

theorem common_sigma [Fintype ι] (x : ∀ i, J i → U) :
    fatAtMany ev C (allOrders n) (fun z => x z.1 z.2) =
      common (fun i => fatAtMany ev C (n i) (x i)) Finset.univ := by
  ext v
  simp only [mem_fatAtMany,mem_common,Finset.mem_univ,forall_const,allOrders]
  exact ⟨fun h i j => h ⟨i,j⟩,fun h z => h z.1 z.2⟩

variable [CharZero K] [IsDomain A] [FiniteDimensional K V] [Nonempty U]
  [∀ i, Fintype (J i)] [Fintype ι] [DecidableEq ι]
  (T : Frame K A) (u : ι → U)
  (p : ∀ i, J i → K × K) (k : ι → ℕ)

theorem simultaneous_open
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : ∀ i, Function.Injective (p i))
    {t : ℤ} (b : replacementBudget ev C u n p k t) :
    principalOn (chartEval ev) (fun y : (Σ i, J i) → U =>
      Function.Injective y ∧ (finrank K (fatAtMany ev C (allOrders n) y) : ℤ) ≤ t) := by
  obtain ⟨x,hx⟩ := simultaneous_instance ev C T u n p k sep ht hp b
  obtain ⟨a,ha,h⟩ := witness_distinct ev C T (allOrders n) sep ht (fun z => x z.1 z.2)
  refine ⟨a,ha,fun y hy => ⟨(h y hy).1,?_⟩⟩
  have e := (h y hy).2
  rw [common_sigma ev C n x] at e
  exact le_trans (Int.ofNat_le.mpr e) hx

end
end BiranII
