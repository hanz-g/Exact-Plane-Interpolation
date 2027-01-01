import EPIPaperICommonApplicationMarkedTracePicard

/-! The residual coefficient is the restriction of the signed corrected plane class times the given conormal. -/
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
open ActualSecondGeometry
open ModifiedCentre (gentleStrict)
open Thickness (baseMap diskMap SmoothingData)
open CurveEuler (curveMap)
open SpecialUnion (oldIdeal gentleJoin)
open SectionCurve (SamePair)
open EPI.ActualNormalConnecting (conormalBundle)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)
open Lift
open LineBundleClass

theorem residual_scalar_class {X Y : Scheme.{u}} (j : X ⟶ Y)
    (P M T : InvertibleSheaf X) (U V : LineBundleClass Y)
    (a : LineBundleClass.pullback j U = mk T) (b : LineBundleClass.pullback j V = mk P)
    (n : ℤ) (x : 0 ≤ n) :
    LineBundleClass.pullback j (U * V ^ n) * mk M =
      mk (scalarLine P M T (n.toNat+1) 1) := by
  rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_zpow,a,b,
    BinaryFrame.scalar_class,Nat.add_sub_cancel,pow_one,← zpow_natCast,Int.toNat_of_nonneg x]
  ac_rfl

theorem MarkedRows.residual_picard (p : Nonnegative D) (x : 0 ≤ (EPI.Mixed.numbers D).x) :
    LineBundleClass.pullback A.G.ideal.subschemeι
      (Lattice.signed A.i (D + (EPI.Mixed.numbers D).x • fast)) *
      LineBundleClass.mk (conormalBundle A.G.cartier) = LineBundleClass.mk (A.residualLine D) := by
  rw [Lattice.signed_add,Lattice.signed_scale]
  exact residual_scalar_class A.G.ideal.subschemeι A.traceLine (conormalBundle A.G.cartier)
    (A.twistSlow D) (Lattice.signed A.i D) (Lattice.signed A.i fast)
    (A.twist_picard p) A.trace_picard (EPI.Mixed.numbers D).x x

end
end EPI.Incidence.Coble.TwoWeights.Applications
