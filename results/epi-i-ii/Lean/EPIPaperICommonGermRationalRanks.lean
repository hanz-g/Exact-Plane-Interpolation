import EPIPaperICommonGermRowBound

/-! Both unfiltered samples can be chosen before all the speeds. The power of the fast curve is then bounded by b. -/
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

theorem FrameAt.rational_ranks
    (sep : b.Cutoff n d) (sep' : b.Cutoff (n+1) e)
    (l₀ : d ≤ r) (l₁ : e ≤ r) (j : a.toNat ≤ r)
    (g : b.Sheet S n r τ₀) (f₁ : b.Sheet S (n+1) r τ₁)
    (F : FullInterval D m) (h : RangeData D m a (n+1) z) :
    profileSize i G C D R z.num.toNat z.den (n+1) a.toNat n = 0 ∧
    (profileSize i G C D R z.num.toNat z.den (n+1) a.toNat (n+1) : ℤ) ≤
      (n+1:ℤ)-a-(EPI.Mixed.numbers D).x-EPI.Elliptic.loss a (EPI.Mixed.numbers D).x (n+1) z := by
  have nn := (h.powers F.1).2
  have y := h.profile.squares
  have s₀ := b.universal_bound (o:=1) sep l₀ j g y.small (by omega) h rfl
  have s₁ := b.universal_bound (o:=0) sep' l₁ j f₁ y.large (by omega) h rfl
  have o := F.2 a n z h
  refine ⟨Nat.eq_zero_of_le_zero (s₀.trans_eq (o.real_ranks h.profile (by omega) τ₀).1),?_⟩
  rw [← (o.real_ranks h.profile (by omega) τ₁).2]
  exact Int.ofNat_le.mpr s₁

end
end EPI.Incidence.Coble.TwoWeights.Branch
