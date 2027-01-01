import EPIPaperICommonGeometricDivision

/-! Read a plane residual section in the same frame used for the weighted symbols. The frame, not the residual section, is fixed in advance. -/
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

structure PlaneAtlas (i : Function.Injective v)
    (C : Realized K (strict v A)) (B₀ : Realized K (strict v B))
    (Y : Actual v A f) (D T : Div) (s : Bin K) (σ : TestRow A → K) where
  model : C.rows
  chart : OnDivisor C model B₀.ideal (markedLine (separate i) D) Y D s σ
  residual : LineFrame ((Scheme.Modules.pullback C.ideal.subschemeι).obj (strict v T))
    chart.ref.domain
  compare : ∀ t : Γ(strict v T,⊤), residual.read (along C (strict v T) t) =
    chart.φ (res f (planeEquiv i T t).val)

abbrev PlaneAtlas.subspace (F : PlaneAtlas i C B₀ Y D T s σ)
    (R : C.rows) (q p a c : ℕ) :=
  target C F.chart F.residual R q p a c

abbrev PlaneAtlas.allowed (F : PlaneAtlas i C B₀ Y D T s σ)
    (R : C.rows) (q p a c : ℕ) :=
  obey C (strict v T) (F.subspace R q p a c)

variable [IsIntegral C.ideal.subscheme]

theorem PlaneAtlas.use_top (F : PlaneAtlas i C B₀ Y D T s σ)
    (R : C.rows) (g : C.cls F.model = C.cls R) {t : Γ(strict v T,⊤)}
    (h : res f (planeEquiv i T t).val ∈ CentralJets.output Y D s σ q p a c) :
    t ∈ F.allowed R q p a c :=
  BinaryFrame.to_target C F.chart F.residual R g (F.compare t) h

theorem PlaneAtlas.use_vanishing (F : PlaneAtlas i C B₀ Y D T s σ)
    (R : C.rows) (g : C.cls F.model = C.cls R)
    (h : Wspace C R B₀.ideal (markedLine (separate i) D) q p a c (a-1) = ⊥) :
    finrank K (space Y D s σ q p a c (a-1)) = 0 :=
  BinaryFrame.to_predecessor C F.chart R g h

end
end EPI.Incidence.Coble.TwoWeights.Disk
