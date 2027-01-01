import EPIPaperICommonEqualChainTwoNodeCriterion

/-! I, §§6–7. Three finite divisors and the bound at infinity read off the unique tuple in the source of the Taylor map. No nonvanishing condition on the individual columns. -/

namespace EPI.FastChain.EqualRay
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Incidence.Coble EPI.Mixed
universe u v
variable {K : Type u} [Field K] {d n : ℕ}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]}
  {t : EPI.Moment.Rotation.Model d n} {S : Subdivision t} {N : ℕ}

section
/-! Clearing the three finite divisors is exact, including empty degree spaces. -/
def Cleared (t : EPI.Moment.Rotation.Model d n) (b : Fin 3 → K) (E : ℤ)
    (p : ℕ → K[X]) : Prop :=
  ∀ i : Fin t.a, ∃ y : degreeLT K (E+1+Line.total t.P i.val+t.R i.val).toNat,
    Line.clear t.a t.P b i.val * y.val = p i.val

theorem Cleared.poles (h : Cleared t b E p) (ha : ∀ i, b i ≠ 0) : PoleBounds t b E p := by
  constructor
  · intro i hi j
    obtain ⟨y,e⟩ := h ⟨i,hi⟩
    have f : Line.clear t.a t.P b i ∣ p i := ⟨y.val,e.symm⟩
    exact dvd_trans (dvd_prod_of_mem
      (fun k => (X-C (b k))^(t.P k (t.a-1)-t.P k i).toNat) (mem_univ j)) f
  · intro i hi hp
    obtain ⟨y,e⟩ := h ⟨i,hi⟩
    change Line.clear t.a t.P b i * y.val = p i at e
    rw [← e] at hp ⊢
    obtain ⟨hf,hy⟩ := mul_ne_zero_iff.mp hp
    have z := mem_degreeLT.mp y.property
    rw [degree_eq_natDegree hy] at z
    have u : y.val.natDegree < (E+1+Line.total t.P i+t.R i).toNat :=
      WithBot.coe_lt_coe.mp z
    rw [natDegree_mul hf hy,Nat.cast_add,(Line.clear_chain ha t.increasing).degree _ hi]
    omega

theorem poles_iff_cleared (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0) :
    PoleBounds t b E p ↔ Cleared t b E p := by
  obtain ⟨A⟩ := subdivision t
  exact ⟨fun h => (h.branches A).column hb ha,fun h => h.poles ha⟩
end

section
/-! The collection of normalized columns is literally a unique element of the source of the paper's jet map. -/
theorem cleared_iff_source (ha : ∀ i, b i ≠ 0) :
    Cleared t b E p ↔ ∃! y : Line.Source K t.a E (Line.total t.P) t.R,
      ∀ i, i < t.a → Line.column t.a E (Line.total t.P) t.R (Line.clear t.a t.P b) i y = p i := by
  constructor
  · intro h
    unfold Cleared at h
    choose y hy using h
    refine ⟨y,?_,?_⟩
    · intro i hi
      rw [Line.column_eq _ hi]
      exact hy ⟨i,hi⟩
    · intro z hz
      funext i
      apply Subtype.ext
      apply mul_left_cancel₀ ((Line.clear_chain ha t.increasing).nonzero _ i.isLt)
      have w := hz i i.isLt
      rw [Line.column_eq _ i.isLt] at w
      exact w.trans (hy i).symm
  · rintro ⟨y,hy,_⟩ i
    have w := hy i i.isLt
    rw [Line.column_eq _ i.isLt] at w
    exact ⟨y i,w⟩
end

section
/-! Source recognition directly on both completed node rings, with arbitrary compatible shears and units. -/
variable {a : Chart (b 0) p t.r.n (PowerSeries K)} {c : Chart (b 1) p t.r.n (PowerSeries K)}
    {g : Chart (b 2) p t.r.n (PowerSeries K)} {h : Chart 0 (backwards N p) t.r.n (PowerSeries K)}

theorem bothNodes_iff_source (S : Subdivision t)
    (hN : ∀ i, i ≤ t.r.n → (p i).natDegree ≤ N)
    (ha : a.t ∣ a.f) (hc : c.t ∣ 1-c.f) (hg : g.t ∣ g.f) (hh : h.t ∣ 1+h.f)
    (ua : a.t = PowerSeries.X) (uc : c.t = PowerSeries.X)
    (ug : g.t = PowerSeries.X) (uh : h.t = PowerSeries.X)
    (hb : Function.Injective b) (hb' : ∀ i, b i ≠ 0) :
    AtNode a c (inner 15 S.k) (S.big.degree t.r.n) (first t 0 t.r.n) (first t 1 t.r.n) ∧
    AtNode g h (inner 5 S.k) (S.small.degree t.r.n)
      (first t 2 t.r.n) ((N:ℤ)-(E+Line.total (first t) t.r.n)) ↔
    ∃! y : Line.Source K t.a E (Line.total t.P) t.R,
      ∀ i, i < t.a → Line.column t.a E (Line.total t.P) t.R (Line.clear t.a t.P b) i y = p i :=
  (bothNodes_iff S hN ha hc hg hh ua uc ug uh).trans
    ((poles_iff_cleared hb hb').trans (cleared_iff_source hb'))
end

end
end EPI.FastChain.EqualRay
