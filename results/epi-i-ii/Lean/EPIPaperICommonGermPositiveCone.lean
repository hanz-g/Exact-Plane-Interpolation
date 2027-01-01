import EPIPaperICommonGermUniformConclusion

/-! Uniformity at the ten equal weights supplies the signs needed to work with the original marked system. -/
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

theorem near_positive (h : InCone D m EPI.Tail.r w (fun _ => 1)) (p : 0 < m) (l : w ≤ 1) :
    Nonnegative D := by
  have a := (abs_lt.mp h.1).1
  have t := EPI.Tail.root_bounds.1
  constructor
  · have k : (0:ℝ) ≤ D.1 / m := by linarith
    rw [le_div_iff₀ p,zero_mul] at k
    exact_mod_cast k
  · intro j
    have b₀ := (abs_lt.mp (h.2 j)).1
    have k : (0:ℝ) ≤ D.2 j / m := by linarith
    rw [le_div_iff₀ p,zero_mul] at k
    exact_mod_cast k

theorem positive_interval :
    ConeEventually (fun D m => Nonnegative D ∧ FullInterval D m)
      EPI.Tail.r (fun _ => 1) := by
  obtain ⟨ε,p,M,r,h⟩ := full_interval
  refine ⟨min ε 1,lt_min p zero_lt_one,M,r,?_⟩
  intro D m n H
  exact ⟨near_positive H (r.trans_le n) (min_le_right _ _),
    h D m n ⟨H.1.trans_le (min_le_left _ _),fun j => (H.2 j).trans_le (min_le_left _ _)⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
