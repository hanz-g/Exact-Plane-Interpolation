import EPIPaperITorusJetRanks
import EPIEllipticMixedProfiles
import EPIPaperICommonLinkedConclusion
import EPIPaperICommonGermFiniteSheets

/-! One height, chosen before the torus and its coefficient field, controls both weighted ranks in Proposition 3.2. -/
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

theorem FrameAt.finite_pair [IsIntegral G.ideal.subscheme]
    (y : SlowData D L z) :
    ∃ d : ℕ, ∀ {k S : Type u} [Field k] [CharZero k] [Field S] [Algebra K S]
      [Algebra (LaurentSeries k) S], TorusRanks k D L z →
      ∀ r ≥ d, ∀ a c : Torus k D,
      b.SampleAt S L z (L.b.toNat-1) r a → b.SampleAt S L z L.b.toNat r c →
      SlowBound i C G D (EPI.Mixed.residual D L) z.den z.num.toNat L.a.toNat L.b.toNat
        (slowNeed D L z) := by
  obtain ⟨p,hp⟩ := b.threshold L z (L.b.toNat-1)
  obtain ⟨q,hq⟩ := b.threshold L z L.b.toNat
  refine ⟨max L.a.toNat (max p q),?_⟩
  intro k S _ _ _ _ _ f r h a c m₁ m₂
  have w := y.contact.right
  obtain ⟨j,h₀⟩ := max_le_iff.mp h
  obtain ⟨u,v₀⟩ := max_le_iff.mp h₀
  have g := y.profiles.large
  rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ L.b.toNat)] at g
  have nz : 0 ≤ (z:ℝ) := by linarith [y.contact.lower]
  have d₁ := b.finite_bound (o:=1) (L:=L) nz y.contact.upper.le
    (b.flat y.contact (by omega)) y.profiles.small (by omega) hp u j m₁
  have d₂ := b.finite_bound (o:=0) (L:=L) nz y.contact.upper.le
    (b.flat y.contact (by omega)) g (by omega) hq v₀ j m₂
  refine ⟨R,Nat.eq_zero_of_le_zero (d₁.trans_eq (f a).1),?_⟩
  rw [← (f c).2]
  exact Int.ofNat_le.mpr d₂

end
end EPI.Incidence.Coble.TwoWeights.Branch
