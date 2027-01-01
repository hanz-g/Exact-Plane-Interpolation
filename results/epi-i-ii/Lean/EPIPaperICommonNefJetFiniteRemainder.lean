import EPIPaperICommonNefJetFirstRay

/-! After the asymptotic input, only integral strip tests beyond the certified interval can remain. -/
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

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open BiranII.OriginalSelectedPlaneHomogeneousSections
open EPI.CobleOriginalPlaneExactSquareEvaluation
open EPI.TenSmall EPI.Sextic
variable {d n : ℕ} {m : Ten → ℕ}
attribute [local instance] planeOver
open EPILinearEquivCokernelOfSquare
open EPI.Roster.Direct

def missing (M : ℕ) : Prop :=
  ∀ n : Fin M, 8208 ≤ n.val → Strip (firstAbove n.val) n.val →
    upperAt (EPI.TenSmall.orders n.val) (firstAbove n.val)

theorem remaining (g : EPI.Ten.VeryGeneral v) (M : ℕ) : smallStrip M ↔ missing M := by
  refine ⟨fun t n _ => t n,fun t n k => ?_⟩
  rcases lt_or_ge n.val 8208 with l|l
  · have z := (at_minimum g _ _).mp
      (theorem_1_1_range (d:=firstAbove n.val) (n:=n.val) g (.inl (by omega)))
    rw [χ_pospart,← length_eq] at z
    exact z.le
  exact t n l k

theorem strip_iff (g : EPI.Ten.VeryGeneral v) :
    Homogeneous g.inj ↔ ∀ d n : ℕ, 8208 ≤ n → Strip d n →
      HomogeneousAt g.inj d n := by
  refine ⟨fun h d n _ _ => h d n,fun t => ?_⟩
  apply (all_iff g).mpr
  apply strip_iff_all.mp
  intro d n h
  rcases lt_or_ge n 8208 with k|k
  · exact ((at_minimum g d n).mp (theorem_1_1_range g (.inl (by omega)))).le
  exact ((at_minimum g d n).mp (t d n k h)).le


end
end EPI.Incidence.Coble.GeometricNef
