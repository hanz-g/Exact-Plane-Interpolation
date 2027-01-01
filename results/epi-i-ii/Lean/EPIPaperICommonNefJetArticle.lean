import EPIPaperICommonNefJetCriterion

/-! I, Theorem A at a specified pair, with the evaluation on the twisting sheaf and its actual codomain. -/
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

abbrev homogeneousLine (i : Function.Injective v) (d n : ℕ) :=
  system (ten i) d (EPI.TenSmall.orders n)

def HomogeneousAt (i : Function.Injective v) (d n : ℕ) : Prop :=
  betti K (homogeneousLine i d n) 0 = (d+2).choose 2 - 10*(n+1).choose 2 ∧
    (euler K (homogeneousLine i d n) = 0 →
      ∃ b : AmbientTop K d ≃ₗ[K] LocalValues (EPI.TenSmall.orders n) v,
        b.toLinearMap = evaluate (EPI.TenSmall.orders n) v d)

def Homogeneous (i : Function.Injective v) : Prop := ∀ d n, HomogeneousAt i d n

theorem numerical (d n : ℕ) :
    (χ d n).toNat = (d+2).choose 2 - 10*(n+1).choose 2 := by
  rw [χ_pospart,original_plane_tri_eq_binomial,original_plane_tri_eq_binomial]

theorem homogeneous_iff (d n : ℕ) :
    HomogeneousAt i d n ↔ planeExact (EPI.TenSmall.orders n) v (d+1) := by
  have t := plane_exact_iff i d (EPI.TenSmall.orders n)
  rw [equal_chi,numerical] at t
  exact ⟨fun h => t.mpr h.1,fun k => ⟨t.mp k,square_of_zero i k⟩⟩

theorem at_minimum (g : EPI.Ten.VeryGeneral v) (d n : ℕ) :
    HomogeneousAt g.inj d n ↔ genericDim (EPI.TenSmall.orders n) (d+1) = (χ d n).toNat := by
  rw [homogeneous_iff,planeExact,g.minimum,χ_pospart,length_eq]


end
end EPI.Incidence.Coble.GeometricNef
