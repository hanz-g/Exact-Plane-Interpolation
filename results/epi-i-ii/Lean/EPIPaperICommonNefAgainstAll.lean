import EPIPaperICommonNefPolarize

/-! Testing all effective Cartier divisors agrees with testing all effective line bundles. -/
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
variable [X.IsProjectiveOver K] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    (P : Marks ι X) {I : X.IdealSheafData}


variable {K P}

theorem Standard.value (h : Standard K P) (t : ℕ) (m : ι → ℕ) :
    along K P (system P t m) w = t - ∑ i, w i * m i := by
  have p (i : ι) :
      classIntersectionNumber K X (system P 0 (Pi.single i 1)) (system P t m) = -(m i:ℤ) := by
    rw [h.pair]
    simp [Pi.single_apply,ite_mul]
  unfold along
  simp_rw [p]
  rw [h.pair]
  simp [sub_eq_add_neg,Finset.sum_neg_distrib]

omit [X.IsProjectiveOver K] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] in
theorem Nef.section (v : Nef K P w) (R : LineBundleClass X) (p : 0 < betti K R 0) :
    0 ≤ along K P R w := by
  obtain ⟨I,c,e⟩ := represented K p
  have u := v I c
  rwa [divisor,e,inv_inv] at u

theorem Nef.positive (v : Nef K P w) (h : Standard K P)
    {t : ℕ} {m : ι → ℕ} (z : 0 < betti K (system P t m) 0) :
    ∑ i, w i*m i ≤ t := by
  have l := v.section _ z
  rw [h.value] at l
  exact sub_nonneg.mp l

end
end EPI.Incidence.Coble.GeometricNef
