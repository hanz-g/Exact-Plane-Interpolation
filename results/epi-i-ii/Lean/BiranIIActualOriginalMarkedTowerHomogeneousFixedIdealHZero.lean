import BiranIIActualOriginalMarkedTowerWeightedLineHZero
import BiranIIOriginalPlaneFixedIdealHomogeneousHZero

/-! II Lemma 10.2: the native global sections on the actual original
arbitrary marked tower are precisely the homogeneous degree forms of
its ONE fixed contracted ideal on the original plane. True same
T,a,Z,K and arbitrary chosen degree representative, no polynomial
model replacing the blowup. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualSiteTensorSection
open BiranII.OriginalPlaneFixedIdealHomogeneous
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_marked_tower_homogeneous_fixed_ideal_hZero
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E)
    (a : Fin n → ℕ) (Z : X.IdealSheafData) (hZ : Z.IsEffectiveCartier)
    (hZClass : mk hZ.toInvertibleSheaf = ∏ i, E i ^ (-(a i : ℤ)))
    (d : ℕ) (L : InvertibleSheaf X)
    (hL : mk L = H^(d : ℤ) * ∏ i, E i ^ (-(a i : ℤ))) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let K := Z.map (originalMarkedTowerDown T)
    let F := originalPlaneFixedIdealForms k K d
    Nonempty (Γ(L.obj,⊤) ≃ₗ[k] F) ∧
      Module.finrank k Γ(L.obj,⊤) = Module.finrank k F := by
  intro overX K F
  let _ : X.Over (Spec (.of k)) := overX
  let _ : (originalPlane k).Over (Spec (.of k)) := ⟨Proj.toSpecCoeff (planeGrading k)⟩
  let Q : (originalPlane k).Modules := Proj.twistingSheaf (planeGrading k) (d : ℤ)
  have h₁ : Nonempty (Γ(L.obj,⊤) ≃ₗ[k] Γ(siteTensor Q K.sheaf,⊤)) :=
    actual_original_marked_tower_weighted_line_hZero hRoster a Z hZ hZClass d L hL
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂,_hInc⟩ := actual_original_plane_fixed_ideal_homogeneous_hZero k K d
  let e : Γ(L.obj,⊤) ≃ₗ[k] F := e₁.trans e₂
  exact ⟨⟨e⟩,e.finrank_eq⟩

end
end BiranII.JointOrdinary
