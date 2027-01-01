import EPI.SeamIntegralFiberThree

/-! Simultaneous geometric realization with integrality, properness, smoothness and intersection. -/
namespace EPI.Incidence.Coble.IntegralFiber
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
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ}
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.Crossing
open EPI.Incidence.Coble.CenterMeet
attribute [local instance 2100] Field.toCommRing
theorem geometric [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ FiberEquation.Complete V W ∧
        IntegralPair v f s ∧ IsIntegral (FiberEquation.center V).subscheme ∧
        One v 67 f 6 s P ∧ Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u,d,r,t,j⟩ := Crossing.geometric e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u,integral_pair (μ:=μ) H u,integral_center u,d,r,t,j⟩

theorem complex :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily (Marked.embed ℂ) v W ∧ FiberEquation.Complete V W ∧
        IntegralPair v f s ∧ IsIntegral (FiberEquation.center V).subscheme ∧
        One v 67 f 6 s P ∧ Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := geometric _

end
end EPI.Incidence.Coble.IntegralFiber
