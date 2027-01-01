import EPIPaperICommonNegativeResidual

/-! A sharper linked inequality. The slow predecessor is charged only in the injective case. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed

variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}
    [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]


variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')
  (R : C.rows) (N : G.rows)


variable {ef : ℤ}

private theorem count_cases {n r d₁ d₂ hf hs b t : ℕ}
    (x : n ≤ r + (d₁+d₂))
    (y : (r:ℤ) ≤ max (hf:ℤ) ((hs:ℤ)+b-ef)) (z : b + d₂ ≤ t) :
    (n:ℤ) ≤ d₁ + max ((hf:ℤ)+d₂) ((hs:ℤ)+t-ef) := by omega

theorem AllLevels.sharp (nf : ¬ f ∣ s) (ns : ¬ s ∣ f) (d : 0 ≤ D.1)
    (ha : 0 < a) (hc : 0 < c) (A : AllLevels F S R N W q p)
    (h : FastTest F S R N D (TwoWeights.remainder D a c) q p a c ef) :
    let T := TwoWeights.remainder D a c
    ∃ e : Function.Injective (centres (marksOf W)), ∀ w : ℕ, max (q*a) (p*c) ≤ w →
    (finrank K (imageAt e D w) : ℤ) ≤
      profileSize i C G D R q p a c (a-1) +
        max ((h0 v (T-fast):ℤ) + profileSize i G C D N p q c a (c-1))
          ((h0 v (T-slow):ℤ) + profileSize i G C D N p q c a c - ef) := by
  intro T
  obtain ⟨e,A⟩ := A
  refine ⟨e,fun w hw => ?_⟩
  obtain ⟨l,m⟩ := max_le_iff.mp hw
  have g := A D a c w d ha hc l m
  rcases le_or_gt 0 T.1 with u|u
  · exact count_cases g.estimate
      (link_on_curves F S R N nf ns u h) ((S.charts (G.cls N) D T).rank_plus N ns p q a hc)
  refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
  have t := Int.ofNat_le.mpr (g.negative e X Y d u)
  rw [Int.natCast_add] at t
  exact t.trans (by omega)

end
end EPI.Incidence.Coble.TwoWeights.Disk
