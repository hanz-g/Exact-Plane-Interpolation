import EPIPaperICommonGermVectorMoveBound

/-! Both real-speed ranks on the actual curve from comparisons in independently chosen parameters. -/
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


open EPI.Elliptic.Binary


include u g q in
theorem FrameAt.moving_ranks (p : b.Parameter)
    (y : RangeData D m a (n+1) w) (F : FullInterval D m)
    (e₀ : b.MovingSheet S n (height D (n+1)) τ₀)
    (e₁ : b.MovingSheet S (n+1) (height D (n+1)) τ₁) :
    EllipticConclusion i R D C a (n+1) w := by
  apply (slowUpper_iff u g q (Nat.succ_pos n) y).mp
  obtain ⟨z,_,h,l,t⟩ := real_order y
  have nn := (h.powers F.1).2
  have r := height_gt D (n+1)
  have c := y.low.trans y.high
  have j : a.toNat ≤ height D (n+1) := by omega
  have p₀ := b.cutoff u q (n:=n) (r:=height D (n+1)) p (by omega)
  have p₁ := b.cutoff u q p r
  have r₀ := b.moving_bound (o:=1) p₀ j e₀ h.profile.squares.small (by omega) h rfl
  have r₁ := b.moving_bound (o:=0) p₁ j e₁ h.profile.squares.large (by omega) h rfl
  have o := F.2 a n z h
  have x := Nat.eq_zero_of_le_zero (r₀.trans_eq (o.real_ranks h.profile (by omega) τ₀).1)
  have inst := finite_profile i G C R D z.num.toNat z.den (n+1) a.toNat n
  change slowUpper i R D C a (n+1) w
  rw [slowUpper,Nat.add_sub_cancel,Nat.cast_add_one,← l,
    ← same_weights (C:=C) i R t,← same_weights (C:=C) i R t]
  refine ⟨Submodule.finrank_eq_zero.mp x,?_⟩
  rw [← (o.real_ranks h.profile (by omega) τ₁).2]
  exact Int.ofNat_le.mpr r₁

end
end EPI.Incidence.Coble.TwoWeights.Branch
