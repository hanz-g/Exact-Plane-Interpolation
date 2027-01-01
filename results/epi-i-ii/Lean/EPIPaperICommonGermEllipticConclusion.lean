import EPIPaperICommonGermSlowCodim

/-! The four conclusions of Proposition 5.1 on the marked curve. The upper estimate is isolated as a separate input. -/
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

structure EllipticConclusion (i : Function.Injective v) (R : G.rows) (D : Div)
    (C : Realized K (strict v fast)) (a : ℤ) (c : ℕ) (w : ℝ) : Prop where
  predecessor : slowSections i R D C a c w (c-1) = ⊥
  dimension : (finrank K (slowSections i R D C a c w c) : ℤ) =
    (c:ℤ)-a-(EPI.Mixed.numbers D).x-EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w
  injective : Function.Injective (slowTop i R D C a c w)
  codimension : 0 < (c:ℤ)-a-(EPI.Mixed.numbers D).x →
    (topCodim i R D C a c w:ℤ) = EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w

include u g q in
theorem slowUpper_iff (p : 0 < c) (y : RangeData D m a c w) :
    slowUpper i R D C a c w ↔ EllipticConclusion i R D C a c w := by
  refine ⟨fun h => ?_,fun h => ⟨h.predecessor,h.dimension.le⟩⟩
  exact ⟨h.1,exact_slow u g q p y h,h.injective y.pos.le p,
    top_codimension u g q p y h⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
