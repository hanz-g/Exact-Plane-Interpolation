import EPIPaperICommonApplicationScalarSystem

/-! Two scalar square tests imply all four original conclusions on the elliptic side. Only the lower test needs mere separation. -/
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

variable {A} {N : A.G.rows} (c : A.ScalarFrame N D)


theorem MarkedRows.ScalarFrame.scalar_ranks
    (q : Nonnegative D) (y : RangeData D m a (n+1) w)
    (e₀ : Function.Injective (c.matrix n (EPI.Elliptic.lower a (EPI.Mixed.numbers D).x n w)))
    (e₁ : Function.Injective (c.matrix (n+1) (EPI.Elliptic.higher a (EPI.Mixed.numbers D).x n w))) :
    EllipticConclusion A.i N D A.C a (n+1) w := by
  let _ := A.integralS
  let _ := A.smoothS
  let _ := Disk.curve_proper A.G
  have : QuasiSeparatedSpace A.G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.G.ideal.subscheme ↘ Spec (.of K))
  apply (slowUpper_iff A.meet A.genusS q (Nat.succ_pos n) y).mp
  have k := slowWeights_mono a (n+1) y.profile.nonneg
  have b := c.bijective q (by simpa only [Nat.cast_add_one] using y.profile.squares.large) e₁
  change slowUpper A.i N D A.C a (n+1) w
  rw [slowUpper,Nat.add_sub_cancel,Nat.cast_add_one,← scalar_extra y.profile]
  exact ⟨BinaryFrame.lower_vanish (M:=conormalBundle A.G.cartier) (L:=A.twistSlow D)
      N.short c.t c.B c.b A.traceCartier c.p c.f c.w k e₀ (scalar_small y.profile),
    BinaryFrame.upper_bound (M:=conormalBundle A.G.cartier) (L:=A.twistSlow D)
      N.short c.t c.B c.b A.traceCartier c.p c.f c.w k b (scalar_large y.profile)⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
