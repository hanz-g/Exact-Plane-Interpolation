import EPI.MiddleCharacters

/-! Literal homogeneous characters, rational slopes arbitrarily close to the nominal ones, and the two jet maps with the same chosen three ends. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line Polynomial

variable {r : Row} {P : Fin 3 → ℕ → ℤ} {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}

theorem nominal (s : admissible r.a r.b r.p r.q) :
    r.shortSlope = σ r.a r.b (speed r.p r.q) ∧
    r.slope = (τ r.a r.b + σ r.a r.b (speed r.p r.q) - 1)/2 := by
  have a : 0 < r.a := by have := s.1; omega
  have q : 0 < r.q := by have := s.2.2.2.1; omega
  obtain ⟨x,y,_⟩ := scaled a q r.d r.m r.b r.p
  have v := scale_pos a q
  unfold Row.shortSlope Row.slope Row.lam Row.den Row.sig
  push_cast
  constructor
  · exact (div_eq_iff v.ne').mpr y.symm
  rw [div_eq_iff (by positivity)]
  linarith only [x,y]

def RationalPoles (r : Row) (P : Fin 3 → ℕ → ℤ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ l s ε : ℚ, 0 < (ε:ℝ) ∧ (ε:ℝ) < δ ∧
    (l:ℝ) = (τ r.a r.b + σ r.a r.b (speed r.p r.q) - 1)/2 + ε ∧
    (s:ℝ) = σ r.a r.b (speed r.p r.q)+ε ∧ Characters r P l s

theorem rational (u : Ready r) (s : admissible r.a r.b r.p r.q) (w : Realization r P) :
    RationalPoles r P := by
  intro δ t
  obtain ⟨ε,a,g⟩ := exists_rat_btwn (lt_min t u.radius_pos)
  obtain ⟨e,h⟩ := lt_min_iff.mp g
  refine ⟨(r.lam:ℚ)/(2*r.den)+ε,(r.sig:ℚ)/r.den+ε,ε,a,e,?_⟩
  rw [← (nominal s).2,← (nominal s).1]
  push_cast
  exact ⟨rfl,rfl,w.2 ε a h.le⟩

theorem oriented (u : Ready r) (w : Realization r P) (k : Fin 3)
    (i j : ℕ) (e : i ≤ j) (y : j < r.a) : P k i ≤ P k j := by
  obtain ⟨p,_,_,q,f⟩ := w.2 _ u.radius_pos le_rfl
  obtain ⟨a,c,d,_⟩ := f i (e.trans_lt y)
  obtain ⟨a',c',d',_⟩ := f j y
  have v : (r.j i:ℝ) ≤ r.j j := by exact_mod_cast (show r.j i ≤ r.j j by unfold Row.j; omega)
  have x := mul_le_mul_of_nonneg_left v p.le
  have z := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr q.le)
  fin_cases k
  · change P 0 i ≤ P 0 j
    rw [← a.floor,← a'.floor]
    exact Int.floor_mono (by linarith only [x])
  · change P 1 i ≤ P 1 j
    rw [← c.floor,← c'.floor]
    exact Int.floor_mono (by linarith only [x])
  · change P 2 i ≤ P 2 j
    rw [← d.floor,← d'.floor]
    exact Int.floor_mono (by linarith only [z])

def testMap (r : Row) (P : Fin 3 → ℕ → ℤ) (b : Fin 3 → K) (e : ℤ) :=
  taylorJets r.a e (total P) (right r) (clear r.a P b) r.lengths

theorem normalized (u : Ready r) (s : admissible r.a r.b r.p r.q) (w : Realization r P)
    (v : ∀ i, b i ≠ 0) :
    Function.Injective (testMap r P b r.deg) ∧ Function.Surjective (testMap r P b (r.deg+1)) ∧
      (Module.finrank K (LinearMap.ker (testMap r P b (r.deg+1))):ℤ) = r.a-defect r := by
  have h := joint u
  rw [← w.1] at h
  have c := clear_chain v (oriented u w)
  have g := c.two_tests r.nested (decrease u) h
  refine ⟨g.1,g.2,?_⟩
  rw [testMap,c.gap_formula r.nested (decrease u) h,sum_gaps,w.1,index u s,neg_neg]

end One

end
end EPI.Tail.Middle
