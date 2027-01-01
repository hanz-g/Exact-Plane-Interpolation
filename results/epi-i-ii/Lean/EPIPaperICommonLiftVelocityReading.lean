import EPIPaperICommonLiftReadsModel
import EPIPaperICommonLiftCrossingPoint

/-! The geometric row of each simultaneous slice has the same velocity class as the polynomial residual test. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
open TangentBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

variable {R : Type u} [CommRing R]
variable {F : TangentBase.Family v R} {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)

open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
attribute [local instance] Hartogs.over


open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CentralJets Cusp Seam Bridge Smoothing EPI.PolynomialJet

theorem read_velocity [Infinite K] {a b : Div} {f s : Bin K}
    (C : Realized K (strict v a)) (B : Realized K (strict v b)) (u : Actual v a f)
    (p : Prime f) (m : MeetsAway C B)
    (c : (planeEquiv F.distinct a C.section₀).val = f)
    (c' : (planeEquiv F.distinct b B.section₀).val = s)
    (L : LiftedLine (fun w => (P w).model.direction) (strict v a))
    (h : ∀ w, L.N w = markedLine (separate_motion F.distinct w) a) (w : Motion K) :
    Reading F.distinct C B u s (differential v a f w)
      (familyClass (fun w => (P w).model.direction) L C w) := by
  have y : ReadsModel (movingSites v w) (residue K) DualNumber.eps F.distinct C B u s
      (differential v a f w) := reads_moving w F.distinct u p m c c'
  exact y (separate_motion F.distinct w) (P w).model.j (P w).centralPlane
    (Thickening.parameterOn K (BlowCenter.family (TangentBase.first v w))) rfl
    (P w).model.T (P w).model.hp _ (realize_velocity (a:=a) P C w L (h w))

end
end EPI.Incidence.Coble.TwoWeights.Lift
