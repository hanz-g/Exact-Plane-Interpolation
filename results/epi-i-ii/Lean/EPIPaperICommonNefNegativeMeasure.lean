import EPIPaperICommonNefExceptionalStep

/-! Removing a fixed exceptional component decreases the sum of excess multiplicities and leaves the positive part unchanged. -/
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


def excess (A : Div) : ℕ := ∑ j, (-A.2 j).toNat

theorem decrease (j : Ten) (p : A.2 j < 0) :
    excess (A-Coble.exceptional j) < excess A := by
  apply Finset.sum_lt_sum
  · intro k _
    simp only [Prod.snd_sub,Pi.sub_apply,Coble.exceptional]
    split <;> omega
  exact ⟨j,Finset.mem_univ _,by
    change (-(A.2 j - (if j = j then (-1:ℤ) else 0))).toNat < (-A.2 j).toNat
    simp only [↓reduceIte]
    omega⟩

theorem same_positive (j : Ten) (p : A.2 j < 0) :
    (A-Coble.exceptional j)⁺ = A⁺ := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · change max (A.1 - 0) 0 = max A.1 0
    rw [sub_zero]
  change max (A.2 k - (if k = j then -1 else 0)) 0 = max (A.2 k) 0
  split
  · subst k
    omega
  rw [sub_zero]

end
end EPI.Incidence.Coble.GeometricNef
