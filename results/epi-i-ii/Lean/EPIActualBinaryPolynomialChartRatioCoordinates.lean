import EPIActualAffineOpenPullbackCoefficient
import EPIActualAffineChartGlobalCoordinates
import EPIPaperICobleStandardBinaryPolynomialProduct
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Read an arbitrary actual homogeneous chart section on the literal
standard binary polynomial coordinate. Specialize the native ratio
only after this affine ring-map identity; no heavy general outer-ratio
telescope is reconstructed. -/
noncomputable section
namespace EPI.ActualBinaryPolynomialChartRatioCoordinates
open EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open EPI.ActualAffineOpenPullbackCoefficient
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualSpecGlobalScalar
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [CommRing K]
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) K
private abbrev Xv (i : Fin 2) : MvPolynomial (Fin 2) K := MvPolynomial.X i
private abbrev D (i : Fin 2) := Proj.basicOpen (G K) (Xv K i)

theorem actual_binary_polynomial_chart_section_coordinate
    {Y : Scheme.{u}} (p : Y ⟶ standardBinaryProj K) (i : Fin 2)
    (T : Y.Opens) (hT : T ≤ p ⁻¹ᵁ D K i)
    {R : Type u} [CommRing R] (e : T.toScheme ≅ Spec (CommRingCat.of R))
    (r : K[X] →+* R)
    (hr : e.inv ≫ (T.ι ≫ p) =
      Spec.map (CommRingCat.ofHom r) ≫ standardBinaryPolynomialChartArrow K i)
    (x : standardBinaryChartRing K i) :
    affineChartGlobalCoordinates e
      (T.topIso.inv (p.appLE (D K i) T hT (Proj.awayToSection (G K) (Xv K i) x))) =
      r (standardBinaryDehom K i x) := by
  let rr := r.comp (standardBinaryDehom K i)
  let k := standardBinaryChartArrow K i
  let a := e.hom ≫ Spec.map (CommRingCat.ofHom rr)
  have hs : e.inv ≫ a = Spec.map (CommRingCat.ofHom rr) := by
    change e.inv ≫ e.hom ≫ _ = _
    exact e.inv_hom_id_assoc _
  have hr' : e.inv ≫ (T.ι ≫ p) = Spec.map (CommRingCat.ofHom rr) ≫ k := by
    rw [hr]
    change Spec.map (CommRingCat.ofHom r) ≫
      Spec.map (CommRingCat.ofHom (standardBinaryDehom K i)) ≫ k = _
    rw [← Spec.map_comp_assoc]
    have hc : CommRingCat.ofHom (standardBinaryDehom K i) ≫ CommRingCat.ofHom r =
        CommRingCat.ofHom rr := rfl
    rw [hc]
  have ha : T.ι ≫ p = a ≫ k :=
    (cancel_epi e.inv).mp (hr'.trans
      (((Category.assoc e.inv a k).symm).trans (congrArg (fun f => f ≫ k) hs)).symm)
  let z := Proj.awayToSection (G K) (Xv K i) x
  let h₁ : (⊤ : T.toScheme.Opens) ≤ (T.ι ≫ p) ⁻¹ᵁ D K i :=
    T.ι_preimage_self.ge.trans (T.ι.preimage_mono hT)
  let h₂ : (⊤ : T.toScheme.Opens) ≤ (a ≫ k) ⁻¹ᵁ D K i :=
    h₁.trans (congrArg (fun f : T.toScheme ⟶ standardBinaryProj K => f ⁻¹ᵁ D K i) ha).le
  have hTop : T.topIso.inv (p.appLE (D K i) T hT z) =
      T.ι.appLE T ⊤ T.ι_preimage_self.ge (p.appLE (D K i) T hT z) :=
    ConcreteCategory.congr_hom (actual_open_top_inverse_eq_inclusion_appLE T) _
  have hComp : T.ι.appLE T ⊤ T.ι_preimage_self.ge (p.appLE (D K i) T hT z) =
      (T.ι ≫ p).appLE (D K i) ⊤ h₁ z :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE T.ι p (D K i) T ⊤ hT
      T.ι_preimage_self.ge) z
  have hArrow : (T.ι ≫ p).appLE (D K i) ⊤ h₁ z = (a ≫ k).appLE (D K i) ⊤ h₂ z :=
    ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ ha (D K i) ⊤ h₁ h₂) z
  have hRead : (a ≫ k).appLE (D K i) ⊤ h₂ z =
      coefficient a x :=
    Proj.comp_awayι_appLE_awayToSection (𝒜 := G K) (standardBinaryVar_mem K i)
      Nat.zero_lt_one a h₂ x
  exact (congrArg (affineChartGlobalCoordinates e)
    (hTop.trans (hComp.trans (hArrow.trans hRead)))).trans
      (RingHom.congr_fun (affineChartGlobalCoordinates_comp_coefficient e a rr hs) x)

end EPI.ActualBinaryPolynomialChartRatioCoordinates
