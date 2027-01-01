import EPI.NegativeRuling

/-! Cyclic symmetrization on the original marked polynomial systems.
This works for arbitrary multiplicities, without any effectivity
test on a blow-up. -/
namespace EPI.PlaneProduct
open EPI.PolynomialJet EPIOneMarkedRees MvPolynomial BiranII Module
open EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι K : Type*} [Field K] {d : ℕ} {p : ι → K × K} {n : ι → ℕ}

theorem pos_iff : 0 < planeDim n p (d+1) ↔ ∃ f ∈ system n p d, f ≠ 0 := by
  let _ : Module.Finite K (system n p d) := Module.Finite.equiv (systemEquiv n p d)
  rw [← system_dimension,finrank_pos_iff,Submodule.nontrivial_iff_ne_bot,
    Submodule.ne_bot_iff]

theorem product {α : Type*} [Fintype α] (ns : α → ι → ℕ) (ds : α → ℕ)
    (h : ∀ i, 0 < planeDim (ns i) p (ds i+1)) :
    0 < planeDim (fun j => ∑ i, ns i j) p ((∑ i, ds i)+1) := by
  choose f hf nz using fun i => pos_iff.mp (h i)
  refine pos_iff.mpr ⟨∏ i, f i,?_,Finset.prod_ne_zero_iff.mpr (fun i _ => nz i)⟩
  have g i := (mem_system _ _ _ _).mp (hf i)
  rw [mem_system]
  refine ⟨(totalDegree_finsetProd _ f).trans (Finset.sum_le_sum fun i _ => (g i).1),?_⟩
  intro j
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (fun i _ => (g i).2 j)

variable [Fintype ι]

theorem generic_product {α : Type*} [Fintype α] (ns : α → ι → ℕ) (ds : α → ℕ)
    (h : ∀ i, 0 < genericDim (ns i) (ds i+1)) :
    0 < genericDim (fun j => ∑ i, ns i j) ((∑ i, ds i)+1) := by
  obtain ⟨p,_,e⟩ := minimum_exists ℚ (fun j => ∑ i, ns i j) ((∑ i, ds i)+1)
  rw [← e]
  exact product ns ds fun i => (h i).trans_le (genericDim_le _ _ _)

theorem symmetrize [AddGroup ι] (h : 0 < genericDim n (d+1)) :
    0 < genericDim (fun _ : ι => ∑ i, n i) (Fintype.card ι * d + 1) := by
  let ns (i : ι) := n ∘ Equiv.addRight i
  have he (i : ι) : 0 < genericDim (ns i) (d+1) := by
    unfold ns
    rw [genericDim_rename]
    exact h
  have s : (fun j => ∑ i, ns i j) = (fun _ : ι => ∑ i, n i) := by
    funext j
    exact Equiv.sum_comp (Equiv.addLeft j) n
  have b := generic_product ns (fun _ => d) he
  rwa [s,Finset.sum_const,Finset.card_univ,smul_eq_mul] at b

theorem weighted_negative (n : Fin 10 → ℕ) (h : 721*d < 228 * ∑ i, n i) :
    genericDim n (d+1) = 0 := by
  by_contra! g
  have p := symmetrize (Nat.pos_of_ne_zero g)
  rw [Fintype.card_fin,Roster.Direct.negative_dimension (by omega)] at p
  exact (Nat.lt_irrefl 0) p

variable (K : Type*) [Field K] [CharZero K]

theorem negative_open (n : Fin 10 → ℕ) (gap : 721*d < 228 * ∑ i, n i) :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      Function.Injective (atSites n p (d+1)) := by
  obtain ⟨P,hP,e⟩ := minimum_single (K := K) n (d+1)
  exact ⟨P,hP,fun p hp => ⟨(e p hp).1,(space_empty _ _ _).mp
    ((e p hp).2.trans (weighted_negative _ gap))⟩⟩

/-- One ordered marking works for all integral weight vectors simultaneously. -/
theorem negative_common [Uncountable K] :
    ∃ p : Fin 10 → K × K, Function.Injective p ∧
      ∀ n : Fin 10 → ℕ, ∀ d : ℕ, 721*d < 228 * ∑ i, n i →
        Function.Injective (atSites n p (d+1)) := by
  obtain ⟨p,hp,e⟩ := minimum_all (ι := Fin 10) (K := K)
  exact ⟨p,hp,fun n d gap => (space_empty _ _ _).mp
    ((e n (d+1)).trans (weighted_negative _ gap))⟩

theorem degree_bound [Uncountable K] :
    ∃ p : Fin 10 → K × K, Function.Injective p ∧
      ∀ (n : Fin 10 → ℕ) (f : R K), f ≠ 0 →
        (∀ i, f ∈ markedIdeal (p i) ^ n i) → 228 * ∑ i, n i ≤ 721*f.totalDegree := by
  obtain ⟨p,hp,e⟩ := negative_common K
  refine ⟨p,hp,fun n f hf h => ?_⟩
  by_contra! lt
  have s := (pos_iff (n := n) (p := p) (d := f.totalDegree)).mpr
    ⟨f,(mem_system _ _ _ _).mpr ⟨le_rfl,h⟩,hf⟩
  exact s.ne' ((space_empty _ _ _).mpr (e n _ lt))

end
end EPI.PlaneProduct
