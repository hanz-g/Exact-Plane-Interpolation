import EPIPaperICommonReadOnStrict

/-! Promote both tests at once to actual pullbacks on the strict curves in the same surface. Neither quotient image is estimated by its dimension. -/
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

theorem one_divided_section
    (F : PlaneAtlas i C G X D T s r) (S : PlaneAtlas i G C Y D T f l)
    (R : C.rows) (N : G.rows)
    (u : C.cls F.model = C.cls R) (v₁ : G.cls S.model = G.cls N)
    (k : DividesInto e i D T f s a c
      (CentralJets.output X D s r q p a c) (CentralJets.output Y D f l p q c a)) :
    GeometricDivision e i D T f s a c (F.allowed R q p a c ⊓ S.allowed N p q c a) := by
  apply widen e i X.nz Y.nz k
  intro t h
  exact ⟨F.use_top R u h.1,S.use_top N v₁ h.2⟩

theorem ResidualTests.geometric
    (k : ResidualTests i X Y W q p U V) (hf : classOfRow v fast r = U)
    (hs : classOfRow v slow l = V) (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c)
    (F : PlaneAtlas i C G X D (TwoWeights.remainder D a c) s r)
    (S : PlaneAtlas i G C Y D (TwoWeights.remainder D a c) f l)
    (R : C.rows) (N : G.rows)
    (u : C.cls F.model = C.cls R) (v₁ : G.cls S.model = G.cls N)
    (h : Wspace C R G.ideal (markedLine (separate i) D) q p a c (a-1) = ⊥)
    (g : Wspace G N C.ideal (markedLine (separate i) D) p q c a (c-1) = ⊥) :
    ∃ e : Function.Injective (centres (marksOf W)),
      GeometricDivision e i D (TwoWeights.remainder D a c) f s a c
        (F.allowed R q p a c ⊓ S.allowed N p q c a) := by
  obtain ⟨e,_,y⟩ := k.data
  exact ⟨e,one_divided_section e F S R N u v₁ (y r l hf hs D a c d ha hc
    (F.use_vanishing R u h) (S.use_vanishing N v₁ g))⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
