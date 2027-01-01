import EPIPaperICommonGermDiagonalRows

/-! Restriction data for one translated diagonal. Pole cancellation is represented by the actual line O(−r[2]⁻¹(P)). -/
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
open MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open CurveEuler (HasGenus)
variable [IsIntegral G.ideal.subscheme] [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
    (u : Lift.MeetsAway C G) (g : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)
    (q : Nonnegative D)
open TauCeti.AlgebraicGeometry (InvertibleSheaf)


def FrameAt.Diagonal (b : FrameAt i t R D) (n r : ℕ) (y : PowerSeries K) : Prop :=
  ∃ (B L : InvertibleSheaf G.ideal.subscheme)
    (J : G.ideal.subscheme.IdealSheafData) (h : J.IsEffectiveCartier),
    B.eulerDegree K = 2 ∧ L.eulerDegree K = -4*(EPI.Mixed.numbers D).x ∧
    h.toInvertibleSheaf.eulerDegree K = -4 ∧
    ∃ (restrict : vanishing i R D C n r →ₗ[K] Γ((withMark B L n h r).obj,⊤))
      (read : Γ((withMark B L n h r).obj,⊤) →ₗ[K] PowerSeries K)
      (w : PowerSeries K), w ≠ 0 ∧
      ∀ x, read (restrict x) = w * b.atSlope y x.val

theorem FrameAt.diagonal_zero {y : PowerSeries K} (d : b.Diagonal n r y)
    (f : 2*(n:ℤ)-4*((EPI.Mixed.numbers D).x+r) < 0)
    (x : vanishing i R D C n r) : b.atSlope y x.val = 0 := by
  obtain ⟨B,L,J,h,p,q,u₀,restrict,read,w,k,e⟩ := d
  have := Disk.curve_proper G
  have m : (withMark B L n h r).eulerDegree K < 0 := by
    rw [jet_degree K h B L n r,p,q,u₀]
    linarith
  have := negative_zero _ m
  exact (mul_eq_zero.mp ((e x).symm.trans
    ((congrArg read (Subsingleton.elim _ _)).trans (map_zero read)))).resolve_left k

end
end EPI.Incidence.Coble.TwoWeights.Branch
