import EPIMarkedNormalRank
import EPIPaperIEulerGeometric
import EPIPaperISectionCurveStrict

/-! The obstruction group on the literal strict transform and its jet cokernel are linearly equivalent. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.PlaneBase (ofRing)
universe u
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

open EPI.ActualNormalConnecting
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open ProjectiveMarks BlowCenter BlowBase CentreCohomology
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open Hartogs
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (graded)
attribute [local instance] MvPolynomial.gradedAlgebra Hartogs.over
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div} {f : Bridge.Bin K}


open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.Normal (Coker)
open EPI.Incidence.Coble.Cusp (fast slow)
open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.CurveEuler (curveMap On HasGenus)
variable {b : ℕ}

structure NormalData (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (I : X.IdealSheafData) (b : ℕ) : Prop where
  cartier : I.IsEffectiveCartier
  rigid : Subsingleton (Cohomology (normal I) 0)
  rank : Module.finrank K (Cohomology (normal I) 1) = b
  higher : ∀ j : ℕ, Subsingleton (Cohomology (normal I) (j+2))

theorem actual_normal [Infinite K] (e : Function.Injective v) (A : Actual v a f)
    (C : Realized K (Hartogs.strict v a)) (d : Module.finrank K (Coker v a) = b) :
    NormalData K (curve v a.1.toNat f) b ∧
    Nonempty (Cohomology (normal (curve v a.1.toNat f)) 1 ≃ₗ[K] Coker v a) := by
  rw [← actual_ideal e A C]
  let _ := overClosed K C.ideal
  obtain ⟨l⟩ := normal_coker e a C
  exact ⟨⟨C.cartier,C.rigid,l.finrank_eq.trans d,C.higher⟩,⟨l⟩⟩

end
end EPI.Incidence.Coble.SectionCurve
