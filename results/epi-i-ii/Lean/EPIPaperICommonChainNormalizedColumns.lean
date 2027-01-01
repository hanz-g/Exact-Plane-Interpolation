import EPIPaperICommonChainFiniteTests

/-! From regular branch bounds, a translated jet and finitely many values to the normalized kernel. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Moment.Line (column clear Source total)
universe u
variable {K F : Type*} [Field K] [Field F] {r : Series}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]}

section
/-! A polynomial on the main component lies in the exact column space from just the four branch bounds. -/
/-- All entries have been multiplied by the same clearing factor.
The right end is infinity, the jet point is zero. -/
structure FourBounds (r : Series) (b : Fin 3 → K) (E : ℤ) (p : ℕ → K[X]) : Prop where
  finite : ∀ i, i < r.a → ∀ j, (X-C (b j))^(r.P j (r.a-1)-r.P j i).toNat ∣ p i
  infinity : ∀ i, i < r.a → p i ≠ 0 →
    ((p i).natDegree:ℤ) ≤ E + Line.total r.P (r.a-1) + r.R i

theorem FourBounds.factor (h : FourBounds r b E p) (hb : Function.Injective b)
    (i : ℕ) (hi : i < r.a) : clear r.a r.P b i ∣ p i := by
  apply prod_dvd_of_coprime _ (fun j _ => h.finite i hi j)
  intro j _ j' _ hj
  exact (pairwise_coprime_X_sub_C hb hj).pow

theorem FourBounds.source (h : FourBounds r b E p) (hb : Function.Injective b)
    (ha : ∀ i, b i ≠ 0) :
    ∃ x : Source K r.a E (Line.total r.P) r.R, ∀ i, i < r.a →
      column r.a E (Line.total r.P) r.R (clear r.a r.P b) i x = p i := by
  have row : ∀ i : Fin r.a, ∃ y : degreeLT K (E+1+Line.total r.P i.val+r.R i.val).toNat,
      clear r.a r.P b i.val * y.val = p i.val := by
    intro i
    obtain ⟨y,e⟩ := h.factor hb i i.isLt
    refine ⟨⟨y,?_⟩,e.symm⟩
    by_cases hy : y=0
    · rw [hy]
      exact Submodule.zero_mem _
    have hD := Line.clear_chain ha r.increasing
    have a := hD.nonzero _ i.isLt
    have t := h.infinity _ i.isLt (e.symm ▸ mul_ne_zero a hy)
    rw [e,natDegree_mul a hy,Nat.cast_add,hD.degree _ i.isLt] at t
    rw [mem_degreeLT,degree_eq_natDegree hy]
    exact WithBot.coe_lt_coe.mpr (show y.natDegree < (E+1+Line.total r.P i.val+r.R i.val).toNat by omega)
  choose y hy using row
  refine ⟨y,fun i hi => ?_⟩
  rw [Line.column_eq _ hi]
  exact hy ⟨i,hi⟩
end

section
/-! Cleared coefficient rows of the translated binary form give the actual normalized jet kernel. -/
def translated (a j : ℕ) (p : ℕ → K[X]) :=
  ∑ i ∈ range a, ((i.choose j):K) • p i

def JetOrders (r : Series) (p : ℕ → K[X]) : Prop :=
  ∀ j, j < r.a → X^(r.q j) ∣ translated r.a j p

theorem FourBounds.kernel (h : FourBounds r b E p) (hb : Function.Injective b)
    (ha : ∀ i, b i ≠ 0) (ht : JetOrders r p) :
    ∃ y : Kernel r b E, ∀ i : Fin r.a, cleared r b E i y = p i := by
  obtain ⟨x,hx⟩ := h.source hb ha
  refine ⟨⟨x,?_⟩,fun i => hx _ i.isLt⟩
  rw [Kernel,LinearMap.mem_ker]
  funext j d
  rw [Series.jets,Line.taylorJets,Line.oriented_apply]
  have e := X_pow_dvd_iff.mp (ht j j.isLt) d d.isLt
  change _ = (0:K)
  rw [← e,translated,← lcoeff_apply, map_sum,functional]
  refine sum_congr rfl fun i hi => ?_
  rw [hx _ (mem_range.mp hi),map_smul,smul_eq_mul,lcoeff_apply]
  rfl
end

section
/-! Comparison by main-component polynomials with a single normalization for each generic section. -/
variable {G : Type*} [AddCommGroup G] [Module F G]
  {H : Set K} {s : Finset (Fin r.a × H)}

structure Survives (r : Series) (b : Fin 3 → K) (E : ℤ) (p : ℕ → K[X]) : Prop where
  nonzero : ∃ i, i < r.a ∧ p i ≠ 0
  poles : FourBounds r b E p
  jets : JetOrders r p

theorem Survives.restrict (h : Survives r b E p) (hb : Function.Injective b)
    (ha : ∀ i, b i ≠ 0) :
    ∃ y : Kernel r b E, y ≠ 0 ∧ ∀ i : Fin r.a, cleared r b E i y = p i := by
  obtain ⟨y,u⟩ := h.poles.kernel hb ha h.jets
  refine ⟨y,?_,u⟩
  obtain ⟨i,hi,e⟩ := h.nonzero
  intro z
  exact e ((u ⟨i,hi⟩).symm.trans (by rw [z,map_zero]))

def ReadsAt (a : s → G →ₗ[F] F) (x : G) (p : ℕ → K[X]) :=
  ∀ i : s, a i x = 0 → (p i.val.1).eval i.val.2.val = 0

theorem sampled_of_polynomials (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0)
    (hH : H.Infinite)
    (h : ∀ s : Finset (Fin r.a × H), s.card ≤ finrank K (Kernel r b E) →
      ∃ a : s → G →ₗ[F] F, ∀ x : G, x ≠ 0 → ∃ p, Survives r b E p ∧ ReadsAt a x p) :
    Sampled F G r b E := by
  refine ⟨H,hH,fun s hs => ?_⟩
  obtain ⟨a,hu⟩ := h s hs
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨p,hp,v⟩ := hu x hx
  obtain ⟨y,hy,t⟩ := hp.restrict hb ha
  refine ⟨y,hy,fun i hi => ?_⟩
  rw [pointCheck,LinearMap.comp_apply,t]
  exact v i hi
end

end
end EPI.FastChain
