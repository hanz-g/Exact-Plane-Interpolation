import EPIPaperICommonNefOpenScale

/-! An exact angular neighborhood on any one ten-point blowup gives the closed-cap version on each very general ten-point blowup in characteristic zero. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}
open EPI.Ten.Nagata EPI.Quartet.Asymptotic
variable {x : Ten → ℝ}


def ClosedConclusion (i : Function.Injective v) (x : Ten → ℝ) : Prop :=
  ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ UniformAt i x r M ∧
    ∀ w : Ten → ℝ, (∑ j, w j ^ 2) = 1 → BiranII.radius (x-w) ≤ r →
      (1,w) ∈ frontier (cone K (ten i)) ∧ 1 - (∑ j, w j^2) = 0 ∧ Strict i 1 w

theorem closed_of_cap {r : ℝ} (l : 0 < r) (c : Cap i x r) :
    ClosedConclusion i x := by
  obtain ⟨M,g,p⟩ := c.full_scale i
  refine ⟨r,M,l,g,p,fun w s t => ?_⟩
  obtain ⟨_,_,a,b,y⟩ := c.2 w ⟨(sphere_equiv w).mpr s,t⟩
  exact ⟨b,y,a⟩

theorem closed_large (z : ClosedConclusion i x) : LargeScale i x := by
  obtain ⟨r,M,l,_,p,_⟩ := z
  exact ⟨r,M,l,fun m u t d => p m u t.le d⟩

theorem corollary_9_5 [CharZero K] (g : EPI.Ten.VeryGeneral v) :
    LargeScale g.inj equalUnit ↔ ClosedConclusion g.inj equalUnit := by
  refine ⟨fun h => ?_,closed_large _⟩
  obtain ⟨r,l,c⟩ := (equal_cap_iff g).mp (h.necessary _)
  exact closed_of_cap _ l c

theorem one_witness [CharZero K] (g : EPI.Ten.VeryGeneral v)
    {F : Type*} [Field F] {y : Ten → F × F} {j : Function.Injective y}
    (z : LargeScale j equalUnit) : ClosedConclusion g.inj equalUnit :=
  (corollary_9_5 g).mp ((proposition_9_1_iff g).mpr (z.necessary j))

end
end EPI.Incidence.Coble.GeometricNef
