import EPIPaperICommonFiniteJetBound

/-! Fix the geometric interpretation of every extension class before choosing the arc, twists and weights. -/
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
open EPI.PolynomialJet
variable {i : Function.Injective v} {C : Realized K (strict v A)} {B₀ : Realized K (strict v B)}
  {σ : TestRow A → K} {Y : Actual v A f}



structure Readings (i : Function.Injective v) (C : Realized K (strict v A))
    (B₀ : Realized K (strict v B)) (Y : Actual v A f) (s : Bin K) (g : C.group → Coker v A) where
  row : C.group → TestRow A → K
  value : ∀ u, classOfRow v A (row u) = g u
  charts : ∀ u D T, PlaneAtlas i C B₀ Y D T s (row u)
  matchesClass : ∀ u D T, C.cls (charts u D T).model = u

variable {g : C.group → Coker v A}

theorem fix_readings (h : Lift.AllReadings i C B₀ Y s g) : Nonempty (Readings i C B₀ Y s g) := by
  unfold Lift.AllReadings Lift.Reading at h
  choose r e t using h
  choose L m using t
  exact ⟨r,e,L,m⟩

abbrev profileSize (i : Function.Injective v) (C : Realized K (strict v A))
    (B₀ : Realized K (strict v B)) (D : Div) (R : C.rows) (q p a c m : ℕ) :=
  finrank K (Wspace C R B₀.ideal (markedLine (separate i) D) q p a c m)

variable (F : Readings i C B₀ Y s g)

abbrev Readings.pass (R : C.rows) (D T : Div) (q p a c : ℕ) :=
  (F.charts (C.cls R) D T).allowed R q p a c

theorem Readings.bound [IsIntegral C.ideal.subscheme] (R : C.rows) (D : Div) (q p a c m : ℕ) :
    finrank K (space Y D s (F.row (C.cls R)) q p a c m) ≤
      profileSize i C B₀ D R q p a c m :=
  (F.charts (C.cls R) D 0).bound R (F.matchesClass _ _ _) q p a c m

theorem Readings.top [IsIntegral C.ideal.subscheme] (R : C.rows) {x : Γ(strict v T,⊤)}
    (h : res f (planeEquiv i T x).val ∈ CentralJets.output Y D s (F.row (C.cls R)) q p a c) :
    x ∈ F.pass R D T q p a c :=
  (F.charts (C.cls R) D T).use_top R (F.matchesClass _ _ _) h

end
end EPI.Incidence.Coble.TwoWeights.Disk
