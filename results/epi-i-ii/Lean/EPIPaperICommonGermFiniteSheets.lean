import EPIPaperICommonGermSlowThreshold

/-! A family of coefficient comparisons on the original field of definition suffices. No change of fields for sections. -/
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

def FrameAt.SampleAt (S : Type u) [Field S] [Algebra K S] [Algebra (LaurentSeries k) S]
    (L : Powers) (z : ℚ) (n r : ℕ) (τ : Torus k D) : Prop :=
  ∃ a g : PowerSeries (PowerSeries S), LocalChange a g ∧
    ∀ x, τ.MatchesTo S n r (pullFrame n a g
      (overRows S (b.rows z.num.toNat z.den L.b.toNat L.a.toNat n x)))

theorem FrameAt.finite_bound (h₀ : 0 ≤ (z:ℝ)) (h₁ : (z:ℝ) ≤ 1/2)
    (flat : ∀ x, FlatJet n (EPI.Elliptic.rows L.a z o)
      (fromTop (b.rows z.num.toNat z.den L.b.toNat L.a.toNat n x)))
    (p : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (u : 0 < n)
    {d r : ℕ} (i₀ : b.Detects L z n d) (h : d ≤ r) (j : L.a.toNat ≤ r)
    (m : b.SampleAt S L z n r τ) :
    profileSize i G C D R z.num.toNat z.den L.b.toNat L.a.toNat n ≤
      Module.finrank (LaurentSeries k) (τ.space L z n o) := by
  obtain ⟨a,g,w,f₀⟩ := m
  have inst : Module.Finite K (level i R D C z.num.toNat z.den L.b.toNat L.a.toNat n) :=
    finite_profile i G C R D _ _ _ _ _
  exact τ.finite_comparison p u h₀ h₁
    (b.rows z.num.toNat z.den L.b.toNat L.a.toNat n) flat i₀ h j w f₀

end
end EPI.Incidence.Coble.TwoWeights.Branch
