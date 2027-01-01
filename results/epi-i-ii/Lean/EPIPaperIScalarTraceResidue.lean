import EPIPaperIScalarSpeeds
import EPIPaperICommonGermPointKernel
import EPIPaperICommonGermLocalParameter

/-! At a rational trace the constant coefficient along any dense branch is the ordinary residue. The parameter need not be unramified. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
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
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open EPI.Mixed EPI.Elliptic

open BinaryFrame
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
   (i : Function.Injective v) (t : AtTrace (K:=K) (traceIdeal G C.ideal) K)
   (R : G.rows) (D : Div)

variable {i t R D} {a x : ℤ} {n : ℕ} {w : ℝ}
open EPI.Elliptic.Scalar

attribute [local instance] BinaryFrame.openAlgebra


theorem AtTrace.residue_value {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    {I : Z.IdealSheafData} (T : AtTrace (K:=K) I K)
    (P : RationalSection K I) {U : Z.Opens} (b : T.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
    (p : (I.support : Set Z) ⊆ U) [QuasiSeparatedSpace Z] (a : IsAffineOpen U) (y : Γ(Z,U)) :
    PowerSeries.constantCoeff (T.read b y) = P.residue p y := by
  have e : y - algebraMap K Γ(Z,U) (P.residue p y) ∈ I.ideal ⟨U,a⟩ := by
    rw [P.kernel p a,RingHom.mem_ker]
    change P.residue p (y - _) = 0
    simp
  have h := PowerSeries.X_dvd_iff.mp (T.trace b a e)
  rw [map_sub,AlgHom.commutes,map_sub] at h
  change PowerSeries.constantCoeff (T.read b y) -
    PowerSeries.constantCoeff (PowerSeries.C (P.residue p y)) = 0 at h
  rwa [PowerSeries.constantCoeff_C,sub_eq_zero] at h

end
end EPI.Incidence.Coble.TwoWeights.Branch
