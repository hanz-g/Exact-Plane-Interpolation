import EPIPaperICommonNefTenCriterion

/-! The nef cone of real marked classes, tested on all actual effective Cartier divisors. -/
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
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

open scoped Classical
open Filter Topology EPI.Quartet.Asymptotic
variable (P : Marks ι X) {U : Set (ι → ℝ)}


def form (R : LineBundleClass X) (z : ℝ × (ι → ℝ)) :=
  z.1 * classIntersectionNumber K X (system P 1 0) R +
    ∑ i, z.2 i * classIntersectionNumber K X (system P 0 (Pi.single i 1)) R

def cone : Set (ℝ × (ι → ℝ)) :=
  {z | ∀ (I : X.IdealSheafData) (c : I.IsEffectiveCartier), 0 ≤ form K P (divisor c) z}

theorem form_one (R : LineBundleClass X) (w : ι → ℝ) :
    form K P R (1,w) = along K P R w := by simp [form,along]

theorem at_one (w : ι → ℝ) : (1,w) ∈ cone K P ↔ Nef K P w := by
  simp only [cone,Nef,Set.mem_ofPred_eq,form_one]

theorem closed_cone : IsClosed (cone K P) := by
  unfold cone
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun I => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  unfold form
  fun_prop

theorem scaled {r : ℝ} (h : 0 < r) (w : ι → ℝ) :
    (r,fun i => r*w i) ∈ cone K P ↔ Nef K P w := by
  have e (R : LineBundleClass X) : form K P R (r,fun i => r*w i) = r*along K P R w := by
    simp [form,along,mul_add,Finset.mul_sum,mul_assoc]
  simp only [cone,Set.mem_ofPred_eq,e,Nef,mul_nonneg_iff_of_pos_left h]

end
end EPI.Incidence.Coble.GeometricNef
