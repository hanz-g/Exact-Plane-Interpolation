import EPIActualSmallerOpenPullbackFrame

/-! Keep one local coefficient with its source/target frame data,
so original pullback consumers need not unfold the O-module formulas. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualSmallerOpenPullbackFrame
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFramedScalarData
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

structure NativeFramedCoefficient {Y : Scheme.{u}} {M N : Y.Modules}
    (m : M ⟶ N) (U : Y.Opens) (a : Γ(Y,U)) where
  sourceFrame : O U.toScheme ≅ M.restrict U.ι
  targetFrame : O U.toScheme ≅ N.restrict U.ι
  coefficient : sourceFrame.hom ≫ (restrictFunctor U.ι).map m =
    (O U.toScheme).globalSectionsSmul (U.topIso.inv a) ≫ targetFrame.hom

def pullNativeFramedCoefficient {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : Y.Modules}
    {m : M ⟶ N} {U : Y.Opens} {a : Γ(Y,U)} (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (s : NativeFramedCoefficient m U a) :
    NativeFramedCoefficient ((pullback f).map m) V (f.appLE U V h a) where
  sourceFrame := actualSmallerOpenPullbackFrame f U V h M s.sourceFrame
  targetFrame := actualSmallerOpenPullbackFrame f U V h N s.targetFrame
  coefficient := actualSmallerOpenPullbackFrame_scalar f U V h m
    s.sourceFrame s.targetFrame a s.coefficient

end EPI.ActualNativeFramedScalarData
