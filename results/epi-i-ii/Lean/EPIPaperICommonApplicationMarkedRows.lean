import EPIPaperICommonApplicationGeometricSequence

/-! Two actual curves on the same surface with the readings, comparison and parameters fixed once. -/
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
open CurveEuler (HasGenus)
open FiberEquation (curve)

structure MarkedRows (v : Ten → K × K) (f s : Bin K) where
  i : Function.Injective v
  C : Realized K (strict v fast)
  G : Realized K (strict v slow)
  X : Actual v fast f
  Y : Actual v slow s
  curveF : C.ideal = curve v 67 f
  curveS : G.ideal = curve v 6 s
  sectionF : (planeEquiv i fast C.section₀).val = f
  sectionS : (planeEquiv i slow G.section₀).val = s
  integralF : IsIntegral C.ideal.subscheme
  integralS : IsIntegral G.ideal.subscheme
  meet : Lift.MeetsAway C G
  smoothF : SmoothOfRelativeDimension 1 (C.ideal.subscheme ↘ Spec (.of K))
  genusF : HasGenus (C.ideal.subscheme ↘ Spec (.of K)) 2
  smoothS : SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))
  genusS : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1
  fastBranch : UniformPowers i G C
  slowBranch : UniformRectangles i C G
  g : C.group → Coker v fast
  l : G.group → Coker v slow
  F : Readings i C G X s g
  S : Readings i G C Y f l
  prescribed : Lift.Prescribed F S

theorem combine (p : Lift.ComparisonPair v f s) (q : EveryPair v f s) :
    Nonempty (MarkedRows v f s) := by
  obtain ⟨i,C,G,X,Y,a,b,c,d,e,h,k,_,g,l,F,S,u,_⟩ := p
  obtain ⟨x,y,w,t,z,r⟩ := q i C G X Y a b e h k
  exact ⟨⟨i,C,G,X,Y,a,b,c,d,e,h,k,x,y,w,t,z,r,g,l,F,S,u⟩⟩


end
end EPI.Incidence.Coble.TwoWeights.Applications
