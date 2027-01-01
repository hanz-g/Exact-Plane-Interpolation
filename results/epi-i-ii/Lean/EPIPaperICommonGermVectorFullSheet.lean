import EPIPaperICommonGermVectorAllCompanions

/-! An unrestricted companion on a single whole basis gives the rectangular comparison in the original two variables. -/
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

theorem FrameAt.full_sheet {z : Nonnegative D}
    (P : EPI.Elliptic.Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l)
    (h : 0 < n) (a : 0 < d) (e : ((n:ℤ)+1)/2-(EPI.Mixed.numbers D).x ≤ d)
    (j : RegularPeriod τ n) (A : b.FullEquations S d z h P.height j) :
    b.Sheet S n d τ := by
  obtain ⟨r,g,δ,hr,hg,H⟩ := (b.full_iff h P.height j z a e).mp A
  let t := EPI.Elliptic.Binary.step n ((n:ℤ)-2*(EPI.Mixed.numbers D).x)
  have ht := EPI.Elliptic.Binary.step_pos P h
  let U := markedWave τ.pointRoot t
  let u := extendAt S g (U 0)
  let v := extendAt S g (U 1)
  have A₀ : EPI.Elliptic.Binary.Adapted r u v τ.trace t :=
    (seed_shift t).adapted (seed_ne_zero k t) ht τ.pointRoot hr hg
  have w := A₀.change ht n
  refine ⟨_,_,change_companion δ w n,fun x => ?_⟩
  rw [← reframe_pull]
  obtain ⟨y,m,t⟩ := (suffix_iff τ h P.height j e).mpr (H x)
  exact EPI.Elliptic.Binary.original τ P h m t

end
end EPI.Incidence.Coble.TwoWeights.Branch
