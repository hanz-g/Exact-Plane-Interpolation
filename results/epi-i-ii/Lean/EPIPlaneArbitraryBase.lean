import EPIPlaneTransverseDisk

/-! The same construction over any extension field, including Laurent series fields with nonconstant ground-field embeddings. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open EPI.Incidence.Coble.MarkedMeet
variable {u : Fin 2 → K}

omit [Algebra K S] in
theorem transverse_map (φ : K →+* S) (a : ¬ FastSmooth.Tangent u f s) :
    ¬ FastSmooth.Tangent (φ ∘ u) (MvPolynomial.map φ f) (MvPolynomial.map φ s) := by
  intro h
  apply a
  intro i j
  have z := h i j
  simp only [MvPolynomial.pderiv_map,MvPolynomial.eval_map,← MvPolynomial.eval₂_comp,
    ← map_mul φ] at z
  exact φ.injective z

theorem prescribe_over (S : Type u) [Field S] [Algebra K S] (q : MarkedMeet.Crossing v f s u)
    {x y : PowerSeries S} (i : PowerSeries.constantCoeff x = 0)
    (j : PowerSeries.constantCoeff y = 0) :
    ∃ w : Fin 2 → PowerSeries S, PowerSeries.constantCoeff ∘ w = algebraMap K S ∘ u ∧
      MvPolynomial.aeval w f = x ∧ MvPolynomial.aeval w s = y := by
  have e (g : Bin K) (h : MvPolynomial.eval u g = 0) :
      MvPolynomial.eval (algebraMap K S ∘ u) (MvPolynomial.map (algebraMap K S) g) = 0 := by
    rw [MvPolynomial.eval_map,← MvPolynomial.eval₂_comp,h,map_zero]
  obtain ⟨w,r,b,c⟩ := prescribe_cross (e f q.2.1) (e s q.2.2.1)
    (transverse_map _ q.2.2.2) i j
  rw [MvPolynomial.aeval_map_algebraMap] at b c
  exact ⟨w,r,b,c⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
