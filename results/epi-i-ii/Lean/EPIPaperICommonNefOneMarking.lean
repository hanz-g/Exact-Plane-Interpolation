import EPIPaperISequenceCone
import EPIPaperICommonNefExactParallel

/-! An open patch proved on just one actual marking in characteristic zero transfers to the generic cone over every characteristic zero field. -/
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


theorem generic_of_exact [CharZero K] (h : ExactCone K (ten i) U) :
    asymptoticCone K U := by
  refine ⟨h.1,?_⟩
  intro S e l
  obtain ⟨M,p⟩ := h.2 S e l
  refine ⟨M,?_⟩
  intro m a b c d
  apply generic_of_one m v (d+1)
  have t := p m a b c d
  rw [ten_sections,expected] at t
  unfold planeExact
  omega

theorem exact_generic_iff [CharZero K] (g : ∀ m d, planeDim m v d = genericDim m d) :
    ExactCone K (ten i) U ↔ asymptoticCone K U :=
  ⟨generic_of_exact i,fun h => exact_of_generic i h g⟩

theorem at_one_marking [CharZero K] (h : ExactCone K (ten i) U) (a : w ∈ U) :
    sequenceRank w :=
  sequence_of_cone (generic_of_exact i h) a

end
end EPI.Incidence.Coble.GeometricNef
