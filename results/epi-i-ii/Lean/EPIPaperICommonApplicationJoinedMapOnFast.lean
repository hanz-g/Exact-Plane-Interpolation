import EPIPaperICommonSymmetricRankOfJoinedMap
import EPIPaperICommonApplicationSmallFastToPair

/-! The matrix is read on the geometric chart of the actual extension class -/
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


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}


abbrev MarkedRows.fastChart (x : A.C.group) (D : Div) (P : Powers) :=
  A.F.charts x D (EPI.Mixed.residual D P)

abbrev MarkedRows.fastMatrix (x : A.C.group) (D : Div) (P : Powers) (z : ℚ)
    (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P))) :=
  joinedMap A.C (A.fastChart x D P).chart (A.fastChart x D P).residual U
    z.den z.num.toNat P.a.toNat P.b.toNat

theorem MarkedRows.fast_matrix_iff (R : A.C.rows)
    (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))
    (n : ¬ f ∣ s) (ha : 0 < P.a.toNat) :
    Function.Injective (A.fastMatrix (A.C.cls R) D P z U) ↔
      A.fastPrevious R D P z = 0 ∧ Disjoint U (A.fastTopImage R D P z) := by
  let r := A.fastChart (A.C.cls R) D P
  have t := nonempty_of_section (r.nonzero n)
  let _ := A.integralF
  have := curve_proper A.C
  obtain ⟨a₁,h⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_eq_add_one] at h
  have := finite_W A.C R A.G.ideal (markedLine (separate A.i) D) z.den z.num.toNat
    (a₁+1) P.b.toNat a₁
  unfold MarkedRows.fastMatrix MarkedRows.fastPrevious MarkedRows.fastTopImage profileSize
  rw [injective_iff_joined,h,Nat.add_sub_cancel,Submodule.finrank_eq_zero]
  exact joined_iff A.C r.chart r.residual U t R (A.F.matchesClass _ _ _)

end
end EPI.Incidence.Coble.TwoWeights.Applications
