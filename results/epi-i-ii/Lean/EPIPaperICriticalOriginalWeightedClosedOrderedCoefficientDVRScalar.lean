import EPIPaperICriticalOriginalProperRelativeClosedOrderedFatPointCRT
import EPIPaperICriticalOriginalProperRelativeFamilyOverDVR
import EPIPaperICriticalOriginalProjectiveNativeHomogeneousPullbackScalar

/-! The original DVR scalar on the native closed structure ring agrees
with the ordinary algebra map in each labelled fat-point quotient. -/
namespace EPIPaperI.CriticalOriginalWeightedClosedOrderedCoefficientDVRScalar
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian
open EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
open EPIPaperI.CriticalOriginalProperRelativeFamilyOverDVR
open EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
theorem actual_closed_weighted_ordered_coefficient_DVR_scalar (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (c : Base k) :
    actualClosedWeightedOrderedJetCoefficient p hp n
      (fun i => algebraMap (Base k) (Plane k ⧸ sameOrderedFatPointFactor p n i) c) =
    ((actualWeightedOnProperRelative p hp n).subschemeι.appTop).hom
      (originalNativeProjectiveTopCoefficient (originalRelativeTwoOpenProjection p hp) c) := by
  let π := originalRelativeTwoOpenProjection p hp
  let J := actualWeightedOnProperRelative p hp n
  let i := J.subschemeι
  let g := original_actual_weighted_closed_to_left p hp n
  let A := CommRingCat.of (Plane k)
  let B := CommRingCat.of (Base k)
  let C : B ⟶ A := CommRingCat.ofHom (MvPolynomial.C : Base k →+* Plane k)
  let ρ := Proj.toSpecCoeff (planeGrading (Base k))
  have h : g ≫ originalReesToDVR p = i ≫ π ≫ ρ := by
    calc
      g ≫ originalReesToDVR p = g ≫ originalRelativeTwoOpenLeft p hp ≫
          originalProperRelativeToDVR p hp :=
        congrArg (fun f => g ≫ f) (original_proper_relative_left_exact_DVR_arrow p hp).symm
      _ = (g ≫ originalRelativeTwoOpenLeft p hp) ≫ originalProperRelativeToDVR p hp :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun t => t ≫ originalProperRelativeToDVR p hp)
        (original_actual_weighted_closed_to_left_comp p hp n)
  have ht : C ≫ (Scheme.ΓSpecIso A).inv ≫ (projection p).appTop ≫ g.appTop =
      (Scheme.ΓSpecIso B).inv ≫ ρ.appTop ≫ π.appTop ≫ i.appTop := by
    calc
      _ = (Scheme.ΓSpecIso B).inv ≫ (g ≫ originalReesToDVR p).appTop := by
        unfold originalReesToDVR
        simp only [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
        rfl
      _ = (Scheme.ΓSpecIso B).inv ≫ (i ≫ π ≫ ρ).appTop :=
        congrArg (fun t => (Scheme.ΓSpecIso B).inv ≫ t.appTop) h
      _ = _ := by simp only [Scheme.Hom.comp_appTop, Category.assoc]
  have hc := congrArg (fun r : B ⟶ Γ(J.subscheme, ⊤) => r.hom c) ht
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hc
  have hπ : π.appLE ⊤ ⊤ (Scheme.Hom.preimage_top π).ge = π.appTop :=
    π.appLE_eq_app
  have hρ : π.appTop.hom (ρ.appTop.hom ((Scheme.ΓSpecIso B).inv.hom c)) =
      originalNativeProjectiveTopCoefficient π c :=
    congrArg (fun r => r.hom (ρ.appTop.hom ((Scheme.ΓSpecIso B).inv.hom c))) hπ.symm
  exact (actualClosedWeightedOrderedJetCoefficient_mk p hp n (MvPolynomial.C c)).trans
    (hc.trans (congrArg i.appTop.hom hρ))

end
end EPIPaperI.CriticalOriginalWeightedClosedOrderedCoefficientDVRScalar
