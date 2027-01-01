import EPIPaperICommonGermPositiveCone

/-! Uniform finite comparison criterion for all four assertions of Proposition 5.1, with the full real speed interval and original upper cap. -/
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

def FiniteComparison (i : Function.Injective v) (R : G.rows) (D : Div)
    (C : Realized K (strict v fast)) (c : ℕ) : Prop :=
  ∃ (t : AtTrace (K:=K) (traceIdeal G C.ideal) K) (b : FrameAt i t R D),
    ∀ d : ℕ, ∃ r ≥ d, ∃ (k S : Type u) (_ : Field k) (_ : CharZero k) (_ : Field S)
      (_ : Algebra K S) (_ : Algebra (LaurentSeries k) S) (τ₀ τ₁ : Torus k D),
      b.Sheet S (c-1) r τ₀ ∧ b.Sheet S c r τ₁

include u g in
theorem finite_test (i : Function.Injective v) (R : G.rows)
    (h : Nonnegative D) (f : FullInterval D m) (t : FiniteComparison i R D C c)
    (y : RangeData D m a c w) : EllipticConclusion i R D C a c w := by
  obtain ⟨_,b,H⟩ := t
  obtain ⟨d,z⟩ := b.uniform_result u g h c
  obtain ⟨r,j,k,S,_,_,_,_,_,τ₀,τ₁,e,l⟩ := H d
  exact z r j e l f y

include u g in
theorem uniform_elliptic (i : Function.Injective v) (R : G.rows) :
    ConeEventually (fun D m => ∀ a c w, RangeData D m a c w →
      FiniteComparison i R D C c → EllipticConclusion i R D C a c w)
      EPI.Tail.r (fun _ => 1) := by
  obtain ⟨ε,p,M,l,h⟩ := positive_interval
  refine ⟨ε,p,M,l,?_⟩
  intro D m h₀ h₁ a c w y t
  obtain ⟨e,f⟩ := h D m h₀ h₁
  exact finite_test u g i R e f t y

end
end EPI.Incidence.Coble.TwoWeights.Branch
