import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftPlanePoint

/-! A single point over the prime (F) detects the kernel on any nonempty reference chart. -/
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
variable {R : Type u} [CommRing R] {d : ℕ}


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
variable {K : Type u} [Field K] {v : Ten → K × K} {b : Ten → R × R}
  {A D₀ : Div} {F : Bin K} {w : TestRow A → K}

variable {S : MarkedFibre v b} {C : Realized K (strict v A)}

open Scheme.IdealSheafData
open IntegralFiber (primePoint)

variable (X : EquationData S C F w) (B : Front S C)


variable [IsIntegral C.ideal.subscheme] [IsIntegral (Surface (coordinates v))]

theorem Front.faithful (l : Nonempty B.region.domain)
    (h : Prime F) (k : C.ideal = FiberEquation.curve v A.1.toNat F) :
    Function.Injective (B.φ X) := by
  obtain ⟨x,xv⟩ := prime_lift S.distinct h X.actual k
  apply (injective_iff_map_eq_zero _).mpr
  intro y a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  change B.reading p = 0 at a
  rw [B.reading_eq] at a
  have m := plane_detect (S.projection C) B.on_plane l _
    (S.project_at xv) _ a
  change MvPolynomial.map S.σ (MvPolynomial.map S.τ p) ∈ (primePoint h).asIdeal at m
  rw [lift_back S.σ S.τ S.retract] at m
  exact Ideal.Quotient.eq_zero_iff_mem.mpr m

end
end EPI.Incidence.Coble.TwoWeights.Lift
