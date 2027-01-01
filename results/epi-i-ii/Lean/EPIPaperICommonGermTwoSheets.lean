import EPIPaperICommonGermOrderedWeights

/-! The symmetric powers and row lengths may be selected after one finite unweighted comparison in each degree. -/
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

theorem FrameAt.uniform_height [IsIntegral G.ideal.subscheme] (n : ℕ) :
    ∃ d : ℕ, ∀ r ≥ d, ∀ {k S : Type u} [Field k] [CharZero k] [Field S] [Algebra K S]
      [Algebra (LaurentSeries k) S] {τ₀ τ₁ : Torus k D},
      b.Sheet S n r τ₀ → b.Sheet S (n+1) r τ₁ →
      ∀ {m a w}, FullInterval D m → RangeData D m a (n+1) w →
        slowUpper i R D C a (n+1) w := by
  obtain ⟨p,hp⟩ := b.detect_all n
  obtain ⟨q,hq⟩ := b.detect_all (n+1)
  refine ⟨max (n+1) (max p q),?_⟩
  intro r h k S _ _ _ _ _ τ₀ τ₁ f₀ f₁ m a w F l
  obtain ⟨j,h₀⟩ := max_le_iff.mp h
  obtain ⟨u,v₀⟩ := max_le_iff.mp h₀
  exact b.real_ranks (d:=p) (e:=q) hp hq u v₀
    (by have := F.1; have := l.low.trans l.high; omega) f₀ f₁ F l

end
end EPI.Incidence.Coble.TwoWeights.Branch
