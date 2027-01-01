import EPIPaperICommonApplicationSignedResidualPicard
import EPIPaperICommonApplicationSimpleAtlas
import EPIPaperICommonApplicationAuxiliaryMark
import EPIPaperICommonEffectiveRankPrecision093

/-! I, §10.1. Tensor by the signed trace power. The resulting line has degree zero and the residual point and scalar label are unchanged. -/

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



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type*} [Field F] [CharZero F] {S : Type*} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)
open LineBundleClass

section
/-! The same residual point for all signed trace exponents. -/
/-- Write L⊗Pˣ in degree zero, even when the trace power is negative. -/
abbrev MarkedRows.zeroTwist (D : Div) :=
  (A.twistSlow D).tensorProduct (A.traceLine.tensorZPow (EPI.Mixed.numbers D).x)

abbrev MarkedRows.zeroFrames (D : Div) :=
  LineAtlas K (traceIdeal A.G A.C.ideal) A.traceLine (conormalBundle A.G.cartier) (A.zeroTwist D)

abbrev MarkedRows.zeroResidual (D : Div) :=
  scalarLine A.traceLine (conormalBundle A.G.cartier) (A.zeroTwist D) 1 1

theorem MarkedRows.zero_degree (p : Nonnegative D) :
    (A.zeroTwist D).eulerDegree K = 0 := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  rw [← eulerDegree_mk,zeroTwist,mk_tensorProduct,mk_tensorZPow,
    eulerDegree_mul_of_smooth,eulerDegree_zpow_of_isIntegral,eulerDegree_mk,eulerDegree_mk,
    A.trace_degrees.2,A.twist_degree p,mul_one,neg_add_cancel]

theorem class_in_degree_zero {X Y : Scheme.{u}} (j : X ⟶ Y)
    (P M T : InvertibleSheaf X) (U V : LineBundleClass Y)
    (a : LineBundleClass.pullback j U = LineBundleClass.mk T)
    (b : LineBundleClass.pullback j V = LineBundleClass.mk P) (n : ℤ) :
    LineBundleClass.pullback j (U * V ^ n) * LineBundleClass.mk M =
      LineBundleClass.mk (scalarLine P M (T.tensorProduct (P.tensorZPow n)) 1 1) := by
  rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_zpow,a,b,BinaryFrame.scalar_class,
    Nat.sub_self,pow_zero,one_mul,pow_one,mk_tensorProduct,mk_tensorZPow,mul_comm]

theorem MarkedRows.zero_residual_picard (p : Nonnegative D) :
    LineBundleClass.pullback A.G.ideal.subschemeι
      (Lattice.signed A.i (D + (EPI.Mixed.numbers D).x • fast)) *
      LineBundleClass.mk (conormalBundle A.G.cartier) = LineBundleClass.mk (A.zeroResidual D) := by
  rw [Lattice.signed_add,Lattice.signed_scale]
  exact class_in_degree_zero A.G.ideal.subschemeι A.traceLine (conormalBundle A.G.cartier)
    (A.twistSlow D) (Lattice.signed A.i D) (Lattice.signed A.i fast)
    (A.twist_picard p) A.trace_picard (EPI.Mixed.numbers D).x

theorem MarkedRows.zero_residual_degree (p : Nonnegative D) :
    (A.zeroResidual D).eulerDegree K = 1 := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have t := A.trace_degrees
  exact (BinaryFrame.scalar_degree (m:=1) (x:=0) t.2 t.1 (by simpa using A.zero_degree p)
    ⟨1,by decide⟩).trans (by decide)
end

section
/-! Choose an atlas in degree zero and recover the original one by tensoring. -/
structure MarkedRows.ZeroAuxiliary (D : Div) where
  s : Γ((A.zeroResidual D).obj,⊤)
  nz : s ≠ 0
  r : RationalSection K ((A.zeroResidual D).zeroIdealSheaf s)
  zero : r.x (IsLocalRing.closedPoint K) ∉ (A.zeroResidual D).obj.nonvanishingLocus s

theorem MarkedRows.zero_atlas (D : Div) : ∃ c : A.zeroFrames D, c.Simple := by
  let _ := Disk.curve_proper A.G
  obtain ⟨p⟩ := rational_trace A.meet
  obtain ⟨t,k,_⟩ := A.slowBranch
  obtain ⟨c,_,r⟩ := choose_atlas A.traceLine (conormalBundle A.G.cartier)
    (A.zeroTwist D) A.G.ideal.subschemeι A.C.cartier p t k
  exact ⟨c,r⟩

theorem MarkedRows.unshift {t : ℕ} (e : -(t:ℤ) = (EPI.Mixed.numbers D).x) :
    Nonempty (((powerLine A.traceLine t).tensorProduct (A.zeroTwist D)).obj ≅
      (A.twistSlow D).obj) := by
  apply mk_eq_mk_iff.mp
  rw [mk_tensorProduct,powerLine_class,zeroTwist,mk_tensorProduct,mk_tensorZPow,← e,zpow_neg,
    zpow_natCast,mul_comm (LineBundleClass.mk (A.twistSlow D)),← mul_assoc,mul_inv_cancel,one_mul]
end

section
/-! The original signed exponent cancels in the plane label, with no lower bound on x. -/
theorem plane_factor_signed {C : Type*} [Field C] (p y : Cˣ) (x : ℤ)
    (n N : ℕ) (h : (n:ℤ)-N = x) :
    normalFactor (p^n / ((-1)^N * y * p^x)) p N = y := by
  have k : p^n = p^x * p^N := by
    rw [← zpow_natCast,← zpow_natCast p N,← zpow_add,show x+(N:ℤ) = n by omega]
  rw [normalFactor,inv_div,k,div_eq_iff_eq_mul,div_eq_iff_eq_mul,
    ← neg_one_mul (p⁻¹),mul_pow,inv_pow]
  calc
    _ = y * (-1)^N * p^x * ((p^N)⁻¹ * p^N) := by rw [inv_mul_cancel,mul_one];ac_rfl
    _ = _ := by
      change y * (-1)^N * p^x * ((p^N)⁻¹ * p^N) =
        y * ((-1)^N * (p^N)⁻¹) * (p^x * p^N)
      ac_rfl

omit [CharZero F] in
theorem torus_label_signed (u : Torus F D)
    (h : (n:ℤ)-scalarDegree D n = (EPI.Mixed.numbers D).x) :
    normalFactor (scalarFactor u n) (u.root^2) (scalarDegree D n) =
      unitMap (includePS F) u.line := by
  let f := Units.map (includePS F).toMonoidHom
  have t : f (-1) = -1 := by
    apply Units.ext
    change includePS F (-1) = -1
    rw [map_neg,map_one]
  have j : (n:ℤ) - (EPI.Mixed.numbers D).x = ↑(scalarDegree D n) := by omega
  have r : f (u.rho n) = (-1)^(scalarDegree D n) * f u.line *
      (u.root^2)^(EPI.Mixed.numbers D).x := by
    rw [Torus.rho,j,zpow_natCast,map_mul,map_mul,map_pow,t,map_zpow,Torus.point,map_pow]
    rfl
  have k := plane_factor_signed (u.root^2) (f u.line) _ n (scalarDegree D n) h
  rw [← r] at k
  exact k
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
