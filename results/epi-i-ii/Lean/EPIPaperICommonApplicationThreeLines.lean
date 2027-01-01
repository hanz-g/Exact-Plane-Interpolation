import EPIPaperICommonApplicationScalarAtlas

/-! Any frames on the three indicated lines suffice. The same scalar tests work simultaneously for every nonsplit slow row. -/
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
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}


theorem MarkedRows.three_lines (q : Nonnegative D)
    (d : LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine)
    (y : RangeData D m a (n+1) w) (c : A.ThreeLines D)
    (e₀ : Function.Injective (c.matrix n (EPI.Elliptic.lower a (EPI.Mixed.numbers D).x n w)))
    (e₁ : Function.Injective (c.matrix (n+1) (EPI.Elliptic.higher a (EPI.Mixed.numbers D).x n w)))
    (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    EllipticConclusion A.i N D A.C a (n+1) w := by
  obtain ⟨z,_,e⟩ := A.lift_lines d N r c
  exact z.scalar_ranks q y (e _ _ e₀) (e _ _ e₁)

end
end EPI.Incidence.Coble.TwoWeights.Applications
