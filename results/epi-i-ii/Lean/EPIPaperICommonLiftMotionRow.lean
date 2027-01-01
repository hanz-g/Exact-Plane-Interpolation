import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftMovingFibre

/-! A given marked motion computes the conormal test with no choice of a compatible lifted curve. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing

open EPI.ActualNormalConnecting.Realized
open CentralJets
open EPI.ExtRow
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

attribute [local instance 2600] markedRing
open TangentBase
variable {K : Type u} [Field K] {v : Ten → K × K}
variable {G : Family v R} {ρ : Reduction G.b G.σ v} (P : ∀ w, TangentBase.Slice G ρ w)
variable {A A' : Div} {f s : Bin K} {C : Realized K (strict v A)}
  {C' : Realized K (strict v A')}

open EPIPaperI.CriticalProjectiveFormsFatPointJets


theorem motion_data (w : Motion K) (i : Function.Injective v)
    (j : Surface (Hartogs.coordinates v) ⟶ Surface (Hartogs.coordinates (movingSites v w)))
    (d : down (Hartogs.coordinates v) ≫ planeMap (residue K) =
      j ≫ down (Hartogs.coordinates (movingSites v w)))
    (z : j.appTop (parameter (movingSites v w) DualNumber.eps) = 0)
    (a : Actual v A f)
    (e : (planeEquiv i A C.section₀).val = f) :
    ∃ r, classOfRow v A r = differential v A f w ∧
      Nonempty (EquationData (over_motion w i j d z) C f r) := by
  obtain ⟨H,h⟩ := lift_plane (liftK K) (mem_sections.mp a.mem).1
  have red : MvPolynomial.map (residue K) (Hartogs.value H) = f := by
    rw [h,lift_back (residue K) (liftK K) (by ext x; rfl)]
  have t : (Hartogs.value H).totalDegree ≤ A.1.toNat :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      (homogeneousChartEquiv (D K) A.1.toNat H).property
  exact ⟨motionRow v A w (Hartogs.value H),motion_class w (Hartogs.value H) red t,
    ⟨⟨a,e,H,red,fun j i => expanded w (Hartogs.value H) red a.mem j i⟩⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
