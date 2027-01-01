import EPIPaperICommonApplicationGeneralQOnFast

/-! The geometric pole test with the reduced deficit, on the actual critical cone -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}


def MarkedRows.poleBounds (O : Fin 2 → K) (N : A.G.rows) : Prop :=
  ConeEventually (fun D m => Critical D m →
    let B := EPI.Mixed.select D m
    let u := EPI.Mixed.speed D m
    Prepared v D m B u → FastData D B u →
    A.polesOnOpen O D B u
      (min (finrank K (A.survivingOnFast N D B u)) (fastNeed D B u).toNat))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.bounds_suffice [CharZero K] [IsAlgClosed K] [Infinite K]
    (n : ¬ f ∣ s) (pr : Prime f) (p₀ : MarkedMeet.Crossing v f s O)
    (d : A.poleBounds O N) : A.selectedSmall N := by
  apply A.small_poles_suffice N n
  obtain ⟨ε,t,M,k,j⟩ := d
  exact ⟨ε,t,M,k,fun D m u h c x => A.test_at_general_point N n pr p₀ x
    (j D m u h c x (x.fast_data c.placed))⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
