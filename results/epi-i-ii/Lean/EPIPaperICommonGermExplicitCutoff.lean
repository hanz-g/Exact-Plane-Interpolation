import EPIPaperICommonParameterTest

/-! Explicit unfiltered cutoff. Reading to height r suffices whenever r exceeds the largest graded degree n−x. -/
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

def FrameAt.Parameter {C : Realized K (strict v A)} {G : Realized K (strict v B)}
    {i : Function.Injective v} {t : AtTrace (K:=K) (traceIdeal G C.ideal) K}
    {R : G.rows} {D : Div} (b : FrameAt i t R D) : Prop := BinaryFrame.Parameter (M:=conormalBundle G.cartier) (L:=onCurve G (markedLine (separate i) D))
    (j:=R.i) (π:=R.p) t b.chart b.atP

include u q in
theorem slow_constant (i : Function.Injective v) (R : G.rows)
    (l : (n:ℤ)-(EPI.Mixed.numbers D).x < r) :
    BinaryFrame.sections K R.i R.p (traceIdeal G C.ideal) (fun _ => r) n
      (onCurve G (markedLine (separate i) D)).obj = ⊥ := by
  have := Disk.curve_proper G
  apply constant_flag (M:=conormalBundle G.cartier) (L:=onCurve G (markedLine (separate i) D))
    R.short (Lattice.trace_cartier u.symm)
  · rw [Lattice.trace_degree i _ Lattice.slow_nonneg Lattice.fast_nonneg,
      Coble.commute slow,FastCurve.numbers.1]
  · rw [Lattice.conormal i G Lattice.slow_nonneg]
    have e : Coble.norm slow = -1 := congrArg (fun x => x.2.1) FastCurve.numbers.2.2
    omega
  · rw [Lattice.conormal i G Lattice.slow_nonneg,Lattice.degree_marked i G Lattice.slow_nonneg q]
    have e : Coble.norm slow = -1 := congrArg (fun x => x.2.1) FastCurve.numbers.2.2
    rw [e,neg_neg,mul_one]
    change (n:ℤ)-(-pair D slow) < r at l
    rwa [sub_neg_eq_add] at l

omit [IsIntegral G.ideal.subscheme] [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))] in
theorem FrameAt.cutoff_of_empty (p : b.Parameter)
    (d : BinaryFrame.sections K R.i R.p (traceIdeal G C.ideal) (fun _ => r) n
      (onCurve G (markedLine (separate i) D)).obj = ⊥) : b.Cutoff n r := by
  have := Disk.curve_proper G
  have : QuasiSeparatedSpace G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (G.ideal.subscheme ↘ Spec (.of K))
  intro L z
  let F := b.rows z.num.toNat z.den L.b.toNat L.a.toNat n
  apply (injective_iff_map_eq_zero (readJet (fun _ => (r:ℤ)) F)).mpr
  intro x h
  have f := (mem_readJet (fun _ => (r:ℤ)) F x).mp (LinearMap.mem_ker.mpr h)
  apply Subtype.ext
  change x.val = 0
  exact rectangle_zero (M:=conormalBundle G.cartier) (L:=onCurve G (markedLine (separate i) D))
    (j:=R.i) (π:=R.p) t b.chart b.atP R.short p d x.val
    fun j k e => f j k (Int.ofNat_lt.mpr e)

include u q in
theorem FrameAt.cutoff (p : b.Parameter)
    (l : (n:ℤ)-(EPI.Mixed.numbers D).x < r) : b.Cutoff n r :=
  b.cutoff_of_empty p (slow_constant u q i R l)

end
end EPI.Incidence.Coble.TwoWeights.Branch
