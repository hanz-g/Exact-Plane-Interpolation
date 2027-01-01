import EPIPaperIActualOriginalTenCenterX0PowerTransport
import Mathlib.AlgebraicGeometry.AffineScheme

/-! On the actual original X₀ coefficient ring, the canonical Spec arrow
of the coordinate equivalence lands in the plane by the original
parameterization. No relative Proj or blowup morphism is introduced. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.NativeFromSpecBridge

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private def nativeRhoRingHom :
    Γ(originalPlane K, (nativeX₀AffineOpen K).val) ⟶ CommRingCat.of (Poly₂ K) :=
  ConcreteCategory.ofHom (C := CommRingCat)
    (X := Γ(originalPlane K, (nativeX₀AffineOpen K).val)) (Y := CommRingCat.of (Poly₂ K))
    (nativeX₀Coefficients K).toRingHom

/-- The exact base arrow used by the graded comparison. -/
def nativeSpecCoordinate :
    affinePlane K ⟶ Spec Γ(originalPlane K, (nativeX₀AffineOpen K).val) :=
  Spec.map (nativeRhoRingHom K)

theorem nativeSpecCoordinate_isIso : IsIso (nativeSpecCoordinate K) := by
  let e := Scheme.Spec.mapIso ((nativeX₀Coefficients K).toCommRingCatIso).op
  change IsIso e.hom
  exact e.isIso_hom

/-- Read the actual relative-Proj affine base arrow in the original
polynomial coordinates; its composition is the original plane map. -/
theorem nativeSpecCoordinate_fromSpec :
    nativeSpecCoordinate K ≫ (nativeX₀AffineOpen K).property.fromSpec = parameterization K := by
  let A := affinePlane K
  let P := originalPlane K
  let U := nativeX₀AffineOpen K
  let φ := parameterization K
  let : IsOpenImmersion φ := by
    rw [show φ = (originalX₀ChartIso K).inv ≫ (originalOpen K).ι from
      parameterization_eq_inv_comp_ι K]
    infer_instance
  have hPre : (⊤ : A.Opens) ≤ φ ⁻¹ᵁ U.val := (φ.preimage_image_eq (⊤ : A.Opens)).ge
  let c : Γ(P, U.val) ⟶ Γ(A, ⊤) := (φ.appIso (⊤ : A.Opens)).hom
  let ι := Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))
  have hc : c = φ.appLE U.val ⊤ hPre := φ.appIso_hom' (⊤ : A.Opens)
  have hChart : Spec.map c ≫ U.property.fromSpec = (isAffineOpen_top A).fromSpec ≫ φ :=
    (congrArg (fun f : Γ(P, U.val) ⟶ Γ(A, ⊤) => Spec.map f ≫ U.property.fromSpec) hc).trans
      (IsAffineOpen.SpecMap_appLE_fromSpec φ U.property (isAffineOpen_top A) hPre)
  have hTop : (isAffineOpen_top A).fromSpec = Spec.map ι.inv :=
    (IsAffineOpen.fromSpec_top (X := A)).trans (Scheme.isoSpec_Spec_inv _)
  have hρ : nativeRhoRingHom K = c ≫ ι.hom := rfl
  have hId : Spec.map ι.hom ≫ Spec.map ι.inv = 𝟙 A := by
    rw [← Spec.map_comp, ι.inv_hom_id, Spec.map_id]
  change Spec.map (nativeRhoRingHom K) ≫ U.property.fromSpec = φ
  calc
    _ = Spec.map (c ≫ ι.hom) ≫ U.property.fromSpec :=
      congrArg (fun g : Γ(P, U.val) ⟶ CommRingCat.of (Poly₂ K) =>
        Spec.map g ≫ U.property.fromSpec) hρ
    _ = Spec.map ι.hom ≫ (Spec.map c ≫ U.property.fromSpec) := by
      rw [Spec.map_comp, Category.assoc]
    _ = Spec.map ι.hom ≫ (Spec.map ι.inv ≫ φ) :=
      congrArg (fun f : Spec Γ(A, ⊤) ⟶ P => Spec.map ι.hom ≫ f)
        (hChart.trans (congrArg (fun j : Spec Γ(A, ⊤) ⟶ A => j ≫ φ) hTop))
    _ = parameterization K := by rw [← Category.assoc, hId, Category.id_comp]

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.NativeFromSpecBridge
