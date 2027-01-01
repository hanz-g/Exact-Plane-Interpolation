import EPIEllipticBinaryFixedDirection
import EPIPaperICommonGermVectorWholeTests

/-! Compare the algebraic sections with the distinguished Fourier direction, without any choice of Fourier sequence. -/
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
variable (p : 0 < n) (h : 0 < (n:ℤ)-2*(EPI.Mixed.numbers D).x) (J : RegularPeriod τ n)

def FrameAt.Fixed (S : Type u) [Field S] [Algebra K S] [Algebra (LaurentSeries k) S]
    (n d : ℕ) (τ : Torus k D) : Prop :=
  ∃ (a g : PowerSeries S),
    PowerSeries.constantCoeff a ≠ 0 ∧ PowerSeries.constantCoeff g ≠ 0 ∧
    let U := markedWave τ.pointRoot (EPI.Elliptic.Binary.step n ((n:ℤ)-2*(EPI.Mixed.numbers D).x))
    ∀ x, ∃ y ∈ baseSpan τ S n,
      Truncated d a (extendAt S g (U 0)) (extendAt S g (U 1))
        (overRows S (b.unfiltered n x)) y

include p h in
omit [CharZero k] in
theorem FrameAt.tate_fixed : b.TateRows S n d τ ↔ b.Fixed S n d τ := by
  let j := EPI.Elliptic.Binary.step n ((n:ℤ)-2*(EPI.Mixed.numbers D).x)
  have hj : 0 < j := Nat.mul_pos (by omega) p
  constructor
  · rintro ⟨a,g,Z,ha,hg,z,f,l⟩
    obtain ⟨v,hv,r⟩ := z.fix_direction f τ.pointRoot hj hg
    refine ⟨a,v,ha,hv,?_⟩
    intro U x
    dsimp only [U]
    rw [← r 0,← r 1]
    exact l x
  rintro ⟨a,g,ha,hg,l⟩
  exact ⟨a,g,seed k j,ha,hg,seed_shift j,seed_ne_zero k j,l⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
