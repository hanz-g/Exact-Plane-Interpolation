import EPI.SeamSmoothFiberCenter

/-! A single arc with the two smooth proper geometric generic curves and the smooth proper central sextic. -/
namespace EPI.Incidence.Coble.SmoothFiber
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
variable {K : Type u} [Field K]
open EPI.Incidence.Coble.CenterMeet
attribute [local instance 2100] Field.toCommRing
theorem geometric [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ FiberEquation.Complete V W ∧
        Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u⟩ := FiberEquation.geometric e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u,pair (μ:=μ) H n u,center_smooth u,center_proper V⟩

theorem complex :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily (Marked.embed ℂ) v W ∧ FiberEquation.Complete V W ∧
        Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := geometric _

end
end EPI.Incidence.Coble.SmoothFiber
