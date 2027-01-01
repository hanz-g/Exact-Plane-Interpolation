import EPIPaperICommonGermDiagonalRestriction

/-! Only n+1 translates are needed. They can be chosen independently in the two degrees. -/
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


def FrameAt.Translates (b : FrameAt i t R D) (n r : ℕ) : Prop :=
  ∃ y : Fin (n+1) → PowerSeries K, Function.Injective y ∧ ∀ j, b.Diagonal n r (y j)

theorem FrameAt.no_diagonal_kernel (d : b.Translates n r)
    (f : 2*(n:ℤ)-4*((EPI.Mixed.numbers D).x+r) < 0) :
    vanishing i R D C n r = ⊥ := by
  obtain ⟨y,p,h⟩ := d
  exact (Submodule.eq_bot_iff _).mpr fun x h' =>
    b.slopes p x fun j => b.diagonal_zero (h j) f ⟨x,h'⟩

include u g q in
theorem FrameAt.short_test (p : b.Parameter)
    (y : RangeData D m a c w) (l : FullInterval D m)
    (d : b.Translates (c-1) r) (e : b.Translates c r) (h : shortHeight D a c ≤ r)
    (f : b.Sheet S (c-1) r τ₀) (k : b.Sheet S c r τ₁) :
    EllipticConclusion i R D C a c w := by
  have c₀ := (y.powers l.1).2
  have n₀ := y.one_column (by omega)
  have f₀ := diagonal_negative D a (b:=c) le_rfl
  cases c with
  | zero => omega
  | succ n =>
    have v := b.cutoff_of_empty p (b.no_diagonal_kernel d (by omega))
    have z := b.cutoff_of_empty p (b.no_diagonal_kernel e (by omega))
    exact (slowUpper_iff u g q (Nat.succ_pos n) y).mp
      (b.real_ranks v z le_rfl le_rfl (n₀.1.trans h) f k l y)

end
end EPI.Incidence.Coble.TwoWeights.Branch
