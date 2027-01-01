import EPIPaperICommonGermEllipticConclusion

/-! A single cutoff for the two unrestricted powers before choosing any row lengths, residue field extension or real speed. -/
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

include u g q
theorem FrameAt.uniform_result (c : ℕ) :
    ∃ d : ℕ, ∀ r ≥ d, ∀ {k S : Type u} [Field k] [CharZero k] [Field S] [Algebra K S]
      [Algebra (LaurentSeries k) S] {τ₀ τ₁ : Torus k D},
      b.Sheet S (c-1) r τ₀ → b.Sheet S c r τ₁ →
      ∀ {m a w}, FullInterval D m → RangeData D m a c w →
        EllipticConclusion i R D C a c w := by
  cases c with
  | zero =>
    refine ⟨0,?_⟩
    intro r h k S _ _ _ _ _ τ₀ τ₁ e f m a w F y
    have := (y.powers F.1).2
    omega
  | succ n =>
    obtain ⟨d,H⟩ := b.uniform_height n
    refine ⟨d,?_⟩
    intro r h k S _ _ _ _ _ τ₀ τ₁ e f m a w F y
    exact (slowUpper_iff u g q (Nat.succ_pos n) y).mp (H r h e f F y)

end
end EPI.Incidence.Coble.TwoWeights.Branch
