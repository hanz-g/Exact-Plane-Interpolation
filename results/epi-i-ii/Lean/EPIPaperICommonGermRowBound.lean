import EPIPaperICommonGermUniformHeight

/-! One bound for all rational speeds using the same unweighted theta comparison. -/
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


def FrameAt.Cutoff (n d : ℕ) : Prop :=
  ∀ (L : Powers) (z : ℚ), b.Detects L z n d

theorem FrameAt.universal_bound {r d : ℕ} (sep : b.Cutoff n d) (l₀ : d ≤ r)
    (j : a.toNat ≤ r) (g : b.Sheet S n r τ)
    (p : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (u : 0 < n)
    (h : RangeData D m a c z) (e : n+o=c) :
    profileSize i G C D R z.num.toNat z.den c a.toNat n ≤
      finrank (LaurentSeries k) (τ.realSpace a z n o) := by
  let L : Powers := ⟨a,c⟩
  have eq : L.b.toNat = c := Int.toNat_natCast _
  have t : RangeData D m L.a L.b.toNat z := eq.symm ▸ h
  have r₀ := b.at_height (L:=L) (o:=o) t (e.trans eq.symm)
    p u (sep L z) l₀ j (b.sample g L z)
  rw [eq] at r₀
  exact r₀

end
end EPI.Incidence.Coble.TwoWeights.Branch
