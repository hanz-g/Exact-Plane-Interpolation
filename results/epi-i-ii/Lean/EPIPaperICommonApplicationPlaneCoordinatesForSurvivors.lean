import EPIPaperICommonApplicationLiftSurvivingSections

/-! The embedding of the surviving subspace in the coordinate ring is independent of all lifts -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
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
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}


def MarkedRows.readsSurvivors (T : Div) (U : Submodule K (OnFast A.C T))
    (j : U →ₗ[K] Coord f) : Prop :=
  ∀ (u : U) (w : Γ(strict v T,⊤)), along A.C (strict v T) w = u.val → j u = A.planeOn T w

theorem MarkedRows.embed_survivors (k : U ≤ A.survivingOnFast N D P z) (n : ¬ f ∣ s) :
    ∃ j : U →ₗ[K] Coord f, Function.Injective j ∧
      A.readsSurvivors (EPI.Mixed.residual D P) U j := by
  obtain ⟨l,m⟩ := A.lift_surviving U N k
  refine ⟨(A.planeOn _).comp l,?_,?_⟩
  · intro x y r
    exact Subtype.ext ((m x).1.symm.trans (((A.plane_iff D _ n (l x) (l y)).mp r).trans (m y).1))
  intro u w h
  exact (A.plane_iff D _ n (l u) w).mpr ((m u).1.trans h.symm)

end
end EPI.Incidence.Coble.TwoWeights.Applications
