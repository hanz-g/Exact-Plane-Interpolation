import EPIPaperICommonGermSlowLineRank

/-! Read the codimension in the actual quotient space. Positivity of t is used only in computing its ambient rank. -/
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

def topCodim (i : Function.Injective v) (R : G.rows) (D : Div)
    (C : Realized K (strict v fast)) (a : ℤ) (c : ℕ) (w : ℝ) : ℕ :=
  finrank K (slowLine i R D C c (slowWeights a c w c) ⧸
    LinearMap.range (slowTop i R D C a c w))

include u in
theorem top_balance (p : 0 < c) (y : RangeData D m a c w)
    (h : slowUpper i R D C a c w) :
    topCodim i R D C a c w + finrank K (slowSections i R D C a c w c) =
      finrank K (slowLine i R D C c (slowWeights a c w c)) := by
  have := finite_slowLine u i R D c (slowWeights a c w c)
  have j := (LinearMap.range (slowTop i R D C a c w)).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (slowUpper.injective y.pos.le p h)] at j
  exact j

theorem weight_last (y : RangeData D m a c w) : (slowWeights a c w c : ℤ) = a := by
  have k := mul_nonneg y.pos.le (Nat.cast_nonneg (α:=ℝ) c)
  have n : (0:ℝ) ≤ a := by linarith [y.gap]
  have v₀ : 0 ≤ a := by exact_mod_cast n
  simp [slowWeights,quotientLength,Int.toNat_of_nonneg v₀]

include u g q in
theorem top_codimension (p : 0 < c) (y : RangeData D m a c w)
    (h : slowUpper i R D C a c w) (t₀ : 0 < (c:ℤ)-a-(EPI.Mixed.numbers D).x) :
    (topCodim i R D C a c w:ℤ) = EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w := by
  have e := congrArg (Nat.cast (R:=ℤ)) (top_balance u p y h)
  have l := slowLine_rank u g q i R c (slowWeights a c w c) (by rw [weight_last y]; exact t₀)
  rw [weight_last y] at l
  rw [Nat.cast_add,exact_slow u g q p y h,l] at e
  omega

end
end EPI.Incidence.Coble.TwoWeights.Branch
