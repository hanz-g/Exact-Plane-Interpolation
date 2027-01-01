import EPIEllipticActualFiniteBoth
import EPIPaperICommonGermExactRectangle

/-! I Proposition 5.1 on one finite chosen equal-weight model: replace
only the cone-eventual determinant input by the original actual
Clean alternative, preserving the same FrameAt, both unfiltered
geometric sheets, cutoff, section spaces, and top coefficient map. -/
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
variable {v : Ten → K × K} {D : Div}

open EPI.Mixed EPI.Elliptic
open BinaryFrame
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
variable {i : Function.Injective v}
variable {t : AtTrace (K:=K) (traceIdeal G C.ideal) K} {R : G.rows}
variable (b : FrameAt i t R D)
open Disk
open scoped LaurentSeries
variable {k : Type u} [Field k] [CharZero k] [Algebra (LaurentSeries k) S]
variable {τ₀ τ₁ : Torus k D} {r : ℕ}
variable {a : ℤ} {c : ℕ} {w : ℝ}
open Module
open MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open CurveEuler (HasGenus)
variable [IsIntegral G.ideal.subscheme]
variable [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
variable (u : Lift.MeetsAway C G) (g : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)
variable (q : Nonnegative D)

include u g q in
theorem FrameAt.actual_finite_clean_rectangle
    {d m : ℤ} {M₀ : ℝ} (hD : D = ((d,fun _ => m):Div))
    (p : b.Parameter) (y : RangeData D M₀ a c w)
    (hx : 0 ≤ (EPI.Mixed.numbers D).x)
    (hs : EPI.Tail.Span d m (c:ℤ) ∨ EPI.Tail.ShortSpan d m (c:ℤ)) (hc : EPI.Period.Clean EPI.Incidence.Marked.w d m (c:ℤ))
    (j : height D c ≤ r) (e : b.Sheet S (c-1) r τ₀) (f : b.Sheet S c r τ₁) :
    EllipticConclusion i R D C a c w := by
  have c₀ := (y.powers hx).2
  subst D
  cases c with
  | zero => omega
  | succ n =>
    have d₀ := (height_gt ((d,fun _ => m):Div) (n+1)).trans_le (Int.ofNat_le.mpr j)
    have p₀ := b.cutoff u q (n:=n) (r:=r) p (by omega)
    have p₁ := b.cutoff u q p d₀
    have := y.low.trans y.high
    obtain ⟨z,_,v₀,hLoss,hWeights⟩ := real_order y
    have o : Both ((d,fun _ => m):Div) a n z := by
      rcases hs with H|H
      · exact actual_equal_Both_of_span v₀.profile H hc
      · exact actual_equal_Both_of_short_span v₀.profile H
    have y₀ := v₀.profile.squares
    have s₀ := b.universal_bound (o:=1) p₀ le_rfl (by omega) e y₀.small (by omega) v₀ rfl
    have s₁ := b.universal_bound (o:=0) p₁ le_rfl (by omega) f y₀.large (by omega) v₀ rfl
    have x := Nat.eq_zero_of_le_zero (s₀.trans_eq (o.real_ranks v₀.profile (by omega) τ₀).1)
    have z₁ : (profileSize i G C ((d,fun _ => m):Div) R z.num.toNat z.den
        (n+1) a.toNat (n+1):ℤ) ≤
        (n+1:ℤ)-a-(EPI.Mixed.numbers ((d,fun _ => m):Div)).x-
          EPI.Elliptic.loss a (EPI.Mixed.numbers ((d,fun _ => m):Div)).x (n+1) z := by
      rw [← (o.real_ranks v₀.profile (by omega) τ₁).2]
      exact Int.ofNat_le.mpr s₁
    have inst := finite_profile i G C R ((d,fun _ => m):Div) z.num.toNat z.den (n+1) a.toNat n
    apply (slowUpper_iff u g q (Nat.succ_pos n) y).mp
    rw [slowUpper,Nat.succ_sub_one,Nat.cast_succ,← hLoss,
      ← same_weights (C:=C) i R hWeights,← same_weights (C:=C) i R hWeights]
    exact ⟨Submodule.finrank_eq_zero.mp x,z₁⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
