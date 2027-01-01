import EPIPaperICommonGermActualPoleBound
import EPIPaperICommonSymmetricSaturatedCancel

/-! The selected point lies off the actual strict slow curve and off the Cartier trace, by plane evaluation -/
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
variable {A : MarkedRows v f s}

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}

variable {Q : Fin 2 → K} (b : A.PointedFast Q)


open IsLocalRing

theorem MarkedRows.PointedFast.off_trace [Infinite K] (n : eval Q s ≠ 0) :
    (centre K ≫ b.arc.g) (closedPoint K) ∉ (traceIdeal A.C A.G.ideal).support := by
  intro h
  have k : s.totalDegree ≤ 6 := by
    have p : (s.totalDegree : ℤ) = 6 := A.Y.degree
    omega
  rw [traceIdeal,support_comap,A.curveS] at h
  let x := (centre K ≫ b.arc.g) (closedPoint K)
  have p : A.C.ideal.subschemeι x ∈
      ((FiberEquation.member 6 s).comap (BlowCenter.down (coordsOf v))).support := by
    rw [FiberEquation.field_curve (separate A.i) k A.Y.order]
    have k₁ : ExceptionalWeight.weight (coordsOf v) (ordersOf slow) * FiberEquation.curve v 6 s ≤ FiberEquation.curve v 6 s :=
      Scheme.IdealSheafData.le_def.mpr fun _ => Ideal.mul_le_right
    exact support_antitone k₁ h
  rw [support_comap] at p
  change (centre K ≫ (b.arc.g ≫ A.C.ideal.subschemeι ≫ BlowCenter.down (coordsOf v)))
    (closedPoint K) ∈ (FiberEquation.member 6 s).support at p
  rw [b.special] at p
  let y := Spec.map (CommRingCat.ofHom (algebraMap K K)) (closedPoint K)
  have a : atMark Q y ∈ (Hypersurface.principal s).support := by
    rw [← FiberEquation.affine_member k,support_comap]
    exact p
  have w : eval Q s ∈ y.asIdeal := Crossing.vanishes a
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ w (isUnit_iff_ne_zero.mpr n))

end
end EPI.Incidence.Coble.TwoWeights.Applications
