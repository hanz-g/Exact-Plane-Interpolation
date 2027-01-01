import EPIPaperICommonGermFlatInterval

/-! Weights for the actual section sheaf indexed by the quotient exponent. Continue by the endpoint above b. -/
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

def slowWeights (a : ℤ) (c : ℕ) (z : ℝ) (j : ℕ) :=
  (quotientLength a c z (min j c)).toNat

theorem real_order (h : RangeData D m a c w) :
    ∃ z : ℚ, (z:ℝ) ≤ w ∧ RangeData D m a c z ∧
      EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c z =
        EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w ∧
      TwoWeights.order z.num.toNat z.den c a.toNat = slowWeights a c w := by
  obtain ⟨y,p,f,g,e⟩ := h.encode
  refine ⟨y,p,f,g,?_⟩
  funext j
  unfold slowWeights
  rw [← e _ (min_le_right _ _),TwoWeights.order,TwoWeights.order,
    show c - min j c = c-j by omega]

abbrev slowSections (i : Function.Injective v) (R : G.rows) (D : Div)
    (C : Realized K (strict v fast)) (a : ℤ) (c : ℕ) (w : ℝ) (n : ℕ) :=
  BinaryFrame.sections K R.i R.p (traceIdeal G C.ideal) (slowWeights a c w) n
    (onCurve G (markedLine (separate i) D)).obj

theorem same_weights (i : Function.Injective v) (R : G.rows)
    (e : TwoWeights.order z.num.toNat z.den c a.toNat = slowWeights a c w) (n : ℕ) :
    level i R D C z.num.toNat z.den c a.toNat n = slowSections i R D C a c w n := by
  unfold level Wspace slowSections
  rw [e]

end
end EPI.Incidence.Coble.TwoWeights.Branch
