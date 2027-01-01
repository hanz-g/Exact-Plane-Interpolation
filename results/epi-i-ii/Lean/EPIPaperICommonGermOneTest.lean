import EPIPaperICommonGermUniformPowers

/-! A single finite test on the unfiltered section spaces, uniform over the slopes and the second cut. -/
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

def FrameAt.Test (b : FrameAt i t R D) (c : ℕ) : Prop :=
  ∃ (k S : Type u) (_ : Field k) (_ : CharZero k) (_ : Field S)
    (_ : Algebra K S) (_ : Algebra (LaurentSeries k) S) (τ₀ τ₁ : Torus k D),
    b.Sheet S (c-1) (height D c) τ₀ ∧ b.Sheet S c (height D c) τ₁

def UniformRectangles (i : Function.Injective v) (C : Realized K (strict v fast))
    (G : Realized K (strict v slow)) : Prop :=
  ∃ t : AtTrace (K:=K) (traceIdeal G C.ideal) K, t.HasParameter ∧
    ConeEventually (fun D m => ∀ R : G.rows, (∃ b : FrameAt i t R D, b.Parameter) ∧
      ∀ b : FrameAt i t R D, b.Parameter → ∀ c, b.Test c →
        ∀ a w, RangeData D m a c w → EllipticConclusion i R D C a c w)
      EPI.Tail.r (fun _ => 1)

include u g in
theorem uniform_rectangles (p : UniformPowers i C G) : UniformRectangles i C G := by
  obtain ⟨t,h,k⟩ := p
  obtain ⟨ε,y,M,l,H⟩ := positive_interval
  refine ⟨t,h,ε,y,M,l,?_⟩
  intro D m n f R
  refine ⟨k R D,?_⟩
  rintro b p c ⟨k,S,_,_,_,_,_,τ₀,τ₁,d,e⟩ a w x
  obtain ⟨q,F⟩ := H D m n f
  exact b.rectangle u g q p x F le_rfl d e

end
end EPI.Incidence.Coble.TwoWeights.Branch
