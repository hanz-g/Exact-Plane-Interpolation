import EPIPaperICommonReadConstant

/-! All the predecessor dimensions are bounded by the geometric dimensions on the original strict transform. -/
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



theorem curve_proper (C : Realized K (strict v A)) :
    IsProper (C.ideal.subscheme ↘ Spec (.of K)) := by
  have := proper_surface (coordinates v)
  change IsProper (C.ideal.subschemeι ≫ BlowCenter.family (coordinates v))
  infer_instance

theorem finite_profile (i : Function.Injective v) (C : Realized K (strict v A))
    (B₀ : Realized K (strict v B)) (R : C.rows) (D : Div) (q p a c m : ℕ) :
    Module.Finite K (Wspace C R B₀.ideal (markedLine (separate i) D) q p a c m) := by
  have := curve_proper C
  exact BinaryFrame.finite_W C R _ _ q p a c m

theorem PlaneAtlas.bound [IsIntegral C.ideal.subscheme]
    (F : PlaneAtlas i C B₀ Y D 0 s σ) (R : C.rows)
    (h : C.cls F.model = C.cls R) (q p a c m : ℕ) :
    finrank K (space Y D s σ q p a c m) ≤
      finrank K (Wspace C R B₀.ideal (markedLine (separate i) D) q p a c m) := by
  have := curve_proper C
  exact BinaryFrame.rank_bound C F.chart F.scalar R h q p a c m

end
end EPI.Incidence.Coble.TwoWeights.Disk
