import EPIPaperICommonLatticeClasses

/-! Polarization at an arbitrary base class on a smooth projective surface. The four classes used for the computation can all be effective. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra

theorem marked_class (D : Div) :
    mk (markedLine (separate i) D) = strictClass i D := by
  unfold strictClass
  rw [← LineBundleClass.mk_tensorProduct]
  exact mk_eq_mk_iff.mpr ⟨SheafOfModules.tensorUnderlyingIso (upstairs (coordsOf v) D.1.toNat)
    (ExceptionalWeight.weight (coordsOf v) (ordersOf D)).sheaf⟩

theorem effective_class (p : Nonnegative D) (h : Effective v D) :
    LineBundleClass.eulerCharBelow K (strictClass i D) 3 = euler D := by
  rw [← marked_class]
  exact (LineBundleClass.eulerCharBelow_mk K (markedLine (separate i) D) 3).trans <|
    effective_euler i p h

open TauCeti.AlgebraicGeometry in
theorem difference (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProjectiveOver K] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    (T M L : LineBundleClass X) :
    LineBundleClass.eulerCharBelow K (T*(M*L)) 3 -
      LineBundleClass.eulerCharBelow K (T*M) 3 -
      LineBundleClass.eulerCharBelow K (T*L) 3 +
      LineBundleClass.eulerCharBelow K T 3 = classIntersectionNumber K X M L := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
  have d := (topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of K)) (n:=2)).le
  rw [← mul_assoc,eulerCharBelow_mul K d (T*M) L,
    classIntersectionNumber_mul_left K d,eulerCharBelow_mul K d T L]
  ring

end
end EPI.Incidence.Coble.TwoWeights.Lattice
