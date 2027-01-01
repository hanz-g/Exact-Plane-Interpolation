import EPIEllipticBinaryFourPolynomials
import EPIPaperICommonGermVectorFullPair

/-! The full family of unfiltered germs may use an unrelated parameter in the target disc. -/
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

open EPI.Elliptic.Binary


def FrameAt.MovingSheet (S : Type u) [Field S] [Algebra K S] [Algebra (LaurentSeries k) S]
    (n r : ℕ) (τ : Torus k D) : Prop :=
  ∃ (e : PowerSeries S ≃ₐ[S] PowerSeries S) (a g : PowerSeries (PowerSeries S)),
    LocalChange a g ∧ ∀ x, τ.MatchesTo S n r
      (pullFrame n a g (changeParameter e n (overRows S (b.unfiltered n x))))

theorem FrameAt.moving_bound (sep : b.Cutoff n r)
    (j : a.toNat ≤ r) (g : b.MovingSheet S n r τ)
    (p : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (u : 0 < n)
    (h : RangeData D m a c z) (e : n+o=c) :
    profileSize i G C D R z.num.toNat z.den c a.toNat n ≤
      finrank (LaurentSeries k) (τ.realSpace a z n o) := by
  let L : Powers := ⟨a,c⟩
  have eq : L.b.toNat = c := Int.toNat_natCast _
  have inst : Module.Finite K (level i R D C z.num.toNat z.den L.b.toNat L.a.toNat n) :=
    finite_profile i G C R D _ _ _ _ _
  obtain ⟨φ,U,V,w,g⟩ := g
  have H := parameter_comparison φ (A:=L) τ p u h.pos.le h.speed
    (b.rows z.num.toNat z.den L.b.toNat L.a.toNat n)
    (b.flat_at (L:=L) h.pos (e.trans eq.symm)) (sep L z) le_rfl j w (fun x => g x.val)
  rw [Torus.space_eq] at H
  change profileSize i G C D R z.num.toNat z.den L.b.toNat a.toNat n ≤
    finrank (LaurentSeries k) (τ.realSpace a z n o) at H
  rwa [eq] at H

end
end EPI.Incidence.Coble.TwoWeights.Branch
