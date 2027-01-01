import EPIPaperICommonGermRationalRanks

/-! Real weights on the geometric section spaces. The same two unfiltered sheets suffice for every admissible speed. -/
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

def slowUpper (i : Function.Injective v) (R : G.rows) (D : Div)
    (C : Realized K (strict v fast)) (a : ℤ) (c : ℕ) (w : ℝ) : Prop :=
  slowSections i R D C a c w (c-1) = ⊥ ∧
    (finrank K (slowSections i R D C a c w c) : ℤ) ≤
      (c:ℤ)-a-(EPI.Mixed.numbers D).x-EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w

theorem FrameAt.real_ranks
    (sep : b.Cutoff n d) (sep' : b.Cutoff (n+1) e)
    (l₀ : d ≤ r) (l₁ : e ≤ r) (j : a.toNat ≤ r)
    (g : b.Sheet S n r τ₀) (f₁ : b.Sheet S (n+1) r τ₁)
    (F : FullInterval D m) (h : RangeData D m a (n+1) w) :
    slowUpper i R D C a (n+1) w := by
  obtain ⟨z,_,v₀,l,q⟩ := real_order h
  obtain ⟨x,y⟩ := b.rational_ranks sep sep' l₀ l₁ j g f₁ F v₀
  have inst := finite_profile i G C R D z.num.toNat z.den (n+1) a.toNat n
  rw [slowUpper,Nat.add_sub_cancel,Nat.cast_add_one,← l,
    ← same_weights (C:=C) i R q,← same_weights (C:=C) i R q]
  exact ⟨Submodule.finrank_eq_zero.mp x,y⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
