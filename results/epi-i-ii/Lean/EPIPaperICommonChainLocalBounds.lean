import EPIPaperICommonChainBranchFrames

/-! On both chains obtain the effective comparison from four local restrictions. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Moment.Line (column clear Source)
universe u
variable {K : Type*} [Field K] {R : Type u} [CommRing R] [IsDomain R] {r : Series}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]} {n : ℕ}

section
/-! Two pairs of independent local charts give all three finite factors and the degree constraint. -/
variable {L T : ℕ} {d e : ℕ → ℕ → ℤ} {s l : ℚ}

def Charts (r : Series) (b : Fin 3 → K) (E : ℤ) (p : ℕ → K[X])
    (L T : ℕ) (d e : ℕ → ℕ → ℤ) : Prop :=
  ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsDomain R₀)
    (R₁ : Type u) (_ : CommRing R₁) (_ : IsDomain R₁)
    (R₂ : Type u) (_ : CommRing R₂) (_ : IsDomain R₂)
    (R₃ : Type u) (_ : CommRing R₃) (_ : IsDomain R₃)
    (N : ℕ) (a : Chart (b 0) p r.n R₀) (c : Chart (b 1) p r.n R₁)
    (g : Chart (b 2) p r.n R₂) (h : Chart 0 (backwards N p) r.n R₃),
    (∀ i, i ≤ r.n → (p i).natDegree ≤ N) ∧
    a.t ∣ a.f ∧ c.t ∣ 1-c.f ∧ g.t ∣ g.f ∧ h.t ∣ 1+h.f ∧
    Along a c L d (r.P 0 r.n) (r.P 1 r.n) ∧
    Along g h T e (r.P 2 r.n) ((N:ℤ)-(E+Line.total r.P r.n))

structure Rounded (r : Series) (L T : ℕ) (d e : ℕ → ℕ → ℤ) : Prop where
  long : ∀ i, i ≤ r.n → SharpPair L (d i) (r.P 0 i) (revLevel r.n (r.P 1) i)
  short : ∀ i, i ≤ r.n → SharpPair T (e i) (r.P 2 i) (revLevel r.n r.R i)

theorem Charts.poles (a : Charts.{u} r b E p L T d e) (h : Rounded r L T d e)
    (hl : 0 < l) (hl' : l < 1) (hs : 0 < s) (hs' : s < 1)
    (v : HasRamp r.n (r.P 0) l ∧ HasRamp r.n (r.P 1) l ∧
      HasRamp r.n (r.P 2) (1-s) ∧ HasRamp r.n r.R (-s)) : FourBounds r b E p := by
  obtain ⟨R₀,_,_,R₁,_,_,R₂,_,_,R₃,_,_,N,g₀,g₁,g₂,g₃,hN,u₀,u₁,u₂,u₃,ht,hz⟩ := a
  obtain ⟨p₀,p₁⟩ := ht.bounds h.long
  obtain ⟨p₂,p₃⟩ := hz.bounds h.short
  obtain ⟨v₀,v₁,v₂,v₃⟩ := v
  have d₃ := g₃.fourthDegree (g₃.fourth v₃ hs hs' u₃) hN p₃
  constructor
  · intro i hi j
    have hi' : i ≤ r.n := by unfold Series.n; omega
    fin_cases j
    · exact g₀.start v₀ hl hl' u₀ _ p₀ i hi'
    · exact g₁.second v₁ hl hl' u₁ _ p₁ i hi'
    · exact g₂.start v₂ (sub_pos.mpr hs') (by linarith only [hs]) u₂ _ p₂ i hi'
  exact fun i hi => d₃ i (by unfold Series.n;omega)
end

end
end EPI.FastChain
