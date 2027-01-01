import EPIPaperICommonGermRealRanks

/-! Under the quotient convention, orders rise to a, and never decrease. -/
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

variable {i t R D} (b : FrameAt i t R D)
variable {n o : ℕ} {L : Powers} {z : ℚ}
open Disk
open scoped LaurentSeries
variable {k : Type u} [Field k] [CharZero k] [Algebra (LaurentSeries k) S]
    {τ : Torus k D} {l : ℕ → ℤ}
variable {a : ℤ} {c : ℕ} {m w : ℝ}
open Module

variable {τ₀ τ₁ : Torus k D} {d e r : ℕ}

theorem slowWeights_mono (a : ℤ) (c : ℕ) (p : 0 ≤ w) :
    Monotone (slowWeights a c w) := by
  intro x y d
  unfold slowWeights quotientLength
  apply Int.toNat_le_toNat
  exact sub_le_sub_left (Int.floor_mono (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Nat.cast_le.mpr (min_le_min_right c d)) _) p)) _

theorem slowWeights_last (a : ℤ) (c : ℕ) (w : ℝ) :
    slowWeights a c w c = a.toNat := by
  simp [slowWeights,quotientLength]

end
end EPI.Incidence.Coble.TwoWeights.Branch
