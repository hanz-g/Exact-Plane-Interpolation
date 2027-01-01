import EPIPaperICommonNefPrimeCoordinates

/-! On all signed classes the surface form agrees with the real intersection pairing. -/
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

open IntegralFiber
open Copies (SpecOf)
variable {f : Bin K} {A : Div}
variable {B : (general v).IdealSheafData} [IsIntegral B.subscheme]
open EPI.Ten.Nagata
variable {d : ℝ}


theorem form_signed (A : Div) (d : ℝ) (w : Ten → ℝ) :
    form K (ten i) (signed i A) (d,w) = pairing d w A := by
  have e (j : Ten) : pair (coords 0 (Pi.single j 1)) A = -A.2 j := by
    simp [pair,coords,Pi.single_apply,ite_mul]
  have l : pair (coords 1 0) A = A.1 := by simp [pair,coords]
  simp only [form,ten_system,signed_intersection,l,pairing,sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_neg,← Int.cast_neg]
  congr 2
  convert e j using 4

def Strict (i : Function.Injective v) (d : ℝ) (w : Ten → ℝ) : Prop :=
  ∀ (B : (general v).IdealSheafData) [IsIntegral B.subscheme] (c : B.IsEffectiveCartier),
    0 < form K (ten i) (divisor c) (d,w)

theorem geometric_strict [Infinite K] (t : StrictlyNef v d w) : Strict i d w := by
  intro B b c
  obtain ⟨A,r,n,e⟩ := curve_coordinates i c
  rw [e,form_signed]
  exact t r n

end
end EPI.Incidence.Coble.GeometricNef
