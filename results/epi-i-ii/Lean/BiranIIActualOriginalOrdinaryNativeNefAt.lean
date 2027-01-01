import BiranIIActualOriginalOrdinaryPlaneSubquadraticNefIff

/-! The exact native nef condition of the ordinary marked-plane component theorem, written once
to keep dependent finite rosters rigid. All witnesses in this proposition are proof-only:
Cartier, integrality, Noetherian, projective, factorial stalks, dimension. The scheme, the
hyperplane and every exceptional class are literal. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open Filter Topology
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def originalOrdinaryNativeNefAt {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (w : Fin s → ℝ) : Prop :=
    let I := originalFiniteProjectiveCenter p
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ Proj.toSpecCoeff (grade k)⟩
    ∃ (hCart : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β).IsEffectiveCartier)
      (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hDim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
      let E (i : Fin s) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
      ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))

theorem actual_original_ordinary_plane_subquadratic_iff_native_nefAt
    {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (hp : Function.Injective p)
    (w : Fin s → ℝ) (R : ℕ → ℝ) (d : ℕ → ℕ) (m : ℕ → Fin s → ℕ)
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1))
    (hm : ∀ i, Tendsto (fun j => (m j i : ℝ)/R j) atTop (𝓝 (w i)))
    (hUnit : (∑ i,w i^2)=1) :
    Tendsto (fun j => (planeDim (m j) p (d j+1) : ℝ)/(R j)^2) atTop (𝓝 0) ↔
      originalOrdinaryNativeNefAt p w := by
  obtain ⟨hCart,hInt,hNoeth,hProj,hFact,hDim,hIff⟩ :=
    actual_original_ordinary_plane_subquadratic_nef_iff p hp
  have h := hIff w R d m hR hd hm hUnit
  unfold originalOrdinaryNativeNefAt
  constructor
  · intro hZero
    exact ⟨hCart,hInt,hNoeth,hProj,hFact,hDim,h.mp hZero⟩
  · rintro ⟨_hCart,_hInt,_hNoeth,_hProj,_hFact,_hDim,hNef⟩
    exact h.mpr hNef

end
end BiranII.JointOrdinary
