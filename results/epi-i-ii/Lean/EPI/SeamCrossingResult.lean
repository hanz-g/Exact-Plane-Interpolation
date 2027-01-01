import EPI.SeamCrossingPoint

/-! The smooth proper generic pair meets transversely in the one specified geometric rational point. -/
namespace EPI.Incidence.Coble.Crossing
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
open EPI.Incidence.Coble.MarkedMeet
variable {K : Type u} [Field K] {v : Ten → K × K} {a b : Div}
variable {f g : Bin K} {z : Fin 2 → K}
open EPI.Incidence.Coble.SmoothFiber
open EPI.Incidence.Coble.CenterMeet
attribute [local instance 2100] Field.toCommRing
theorem geometric [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ FiberEquation.Complete V W ∧
        One v 67 f 6 s P ∧ Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u,r,t,j⟩ := SmoothFiber.geometric e
  obtain ⟨_,w,_⟩ := r.comparison
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u,one (K:=Geometric K) (a:=Cusp.fast) (b:=Cusp.slow) w.apart
    H.fast_smooth.actual H.smooth.actual H.single,r,t,j⟩

theorem complex :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily (Marked.embed ℂ) v W ∧ FiberEquation.Complete V W ∧
        One v 67 f 6 s P ∧ Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := geometric _

end
end EPI.Incidence.Coble.Crossing
