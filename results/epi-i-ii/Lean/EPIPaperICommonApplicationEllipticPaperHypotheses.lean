import EPIPaperICommonApplicationActualEllipticRanks
import EPIEllipticOriginalQuotients

/-! The numerical hypotheses of I, (5.1), written with the original sum and its sign -/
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




variable {b : ℕ} {eₛ : ℤ}

theorem elliptic_loss_iff (x : ℤ) :
    2 * (-eₛ) = (b:ℤ)*((b:ℤ)-1-2*x) -
      2 * ∑ j ∈ Finset.range b, (a - ⌊w*((b:ℝ)-j)⌋) ↔
    eₛ = EPI.Elliptic.loss a x b w := by
  change 2 * (-eₛ) = (b:ℤ)*((b:ℤ)-1-2*x) -
    2 * ∑ j ∈ Finset.range b, quotientLength a b w j ↔ _
  rw [← manuscript_loss]
  omega

theorem elliptic_weights (p : 0 < w) (g : 1 < (a:ℝ)-w*b) (j : ℕ) (h : j ≤ b) :
    (slowWeights a b w j : ℤ) = a - ⌊w*((b:ℝ)-j)⌋ := by
  have r : ⌊w*((b:ℝ)-j)⌋ < a := Int.floor_lt.mpr (by
    linarith [mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) j)])
  rw [slowWeights,min_eq_left h,quotientLength,Int.toNat_of_nonneg (by omega)]

def MarkedRows.nonsplit (N : A.G.rows) : Prop :=
  ¬ ∃ r : conormal A.G.ideal ⟶ N.E, r ≫ N.p = 𝟙 (conormal A.G.ideal)

theorem MarkedRows.nonsplit_iff (N : A.G.rows) : A.nonsplit N ↔ A.G.cls N ≠ 0 := by
  exact (not_congr ((classify_conormal A.G.cartier).2.2 N)).symm

end
end EPI.Incidence.Coble.TwoWeights.Applications
