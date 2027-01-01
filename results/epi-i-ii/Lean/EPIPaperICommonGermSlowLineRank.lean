import EPIPaperICommonTopRank

/-! Degree and rank of the actual top quotient on the slow curve. At degree zero no dimension-one assumption is introduced. -/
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

include u
theorem finite_slowLine (i : Function.Injective v) (R : G.rows) (D : Div) (c r : ℕ) :
    Module.Finite K (slowLine i R D C c r) := by
  have := curve_proper G
  exact finite_lineJets (M:=conormalBundle G.cartier) R.short K
    (onCurve G (markedLine (separate i) D)) c (Lattice.trace_cartier u.symm) r

include g q
theorem slowLine_rank (i : Function.Injective v) (R : G.rows)
    (c r : ℕ) (p : 0 < (c:ℤ)-r-(EPI.Mixed.numbers D).x) :
    (finrank K (slowLine i R D C c r) : ℤ) =
      (c:ℤ)-r-(EPI.Mixed.numbers D).x := by
  have := curve_proper G
  obtain ⟨_,k⟩ := Lattice.pointed u.symm
  let h := Lattice.trace_cartier u.symm
  have d := congrArg (fun x => x.2.1) FastCurve.numbers.2.2
  change Coble.norm slow = -1 at d
  let T := (c:ℤ)-r-(EPI.Mixed.numbers D).x
  have l : 2*((1:ℕ):ℤ)-2 < T := by norm_num; exact p
  have e : c*(conormalBundle G.cartier).eulerDegree K +
      (onCurve G (markedLine (separate i) D)).eulerDegree K +
      r*h.toInvertibleSheaf.eulerDegree K = T := by
    rw [Lattice.conormal i G Lattice.slow_nonneg,
      Lattice.degree_marked i G Lattice.slow_nonneg q,
      Lattice.trace_degree i h Lattice.slow_nonneg Lattice.fast_nonneg,d,Coble.commute slow,
      FastCurve.numbers.1]
    change _ = (c:ℤ)-r-(-pair D slow)
    ring
  have f := lineJets_rank (M:=conormalBundle G.cartier) R.short h k g
    (onCurve G (markedLine (separate i) D)) c r e l
  exact f.trans (by change T + 1 - ((1:ℕ):ℤ) = T; omega)

end
end EPI.Incidence.Coble.TwoWeights.Branch
