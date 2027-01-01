import EPIActualAffineOpenPullbackCoefficient

/-! Keep the actual affine chart and its verified coefficient readback
together. This is a typed presentation of the already verified
existence theorem, not a new geometric comparison. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {A B : CommRingCat.{u}} {W X : Scheme.{u}}
variable (j : Spec A ⟶ X) [IsOpenImmersion j] (w : Spec B ⟶ W) (f : W ⟶ X) (k : A ⟶ B)

structure ActualAffineOpenPullbackCoordinateData where
  chart : Spec B ≅ (f ⁻¹ᵁ j.opensRange).toScheme
  chart_over : chart.hom ≫ (f ⁻¹ᵁ j.opensRange).ι = w
  coordinate : ∀ b : A,
    (Scheme.ΓSpecIso B).hom
      (chart.hom.appTop ((morphismRestrict f j.opensRange).appTop
        (j.opensRange.topIso.inv ((EPI.ActualOpenRangeCoefficient.actual_open_range_coordinate_iso j).inv b)))) = k b

def actualAffineOpenPullbackCoordinateData_of_square
    (h : IsPullback (Spec.map k) w j f) : ActualAffineOpenPullbackCoordinateData j w f k := by
  let hE := actual_affine_open_pullback_reads_literal_ring_map j w f k h
  exact ⟨Classical.choose hE,(Classical.choose_spec hE).1,(Classical.choose_spec hE).2⟩

def ActualAffineOpenPullbackCoordinateData.read
    (D : ActualAffineOpenPullbackCoordinateData j w f k) :
    Γ((f ⁻¹ᵁ j.opensRange).toScheme,⊤) ⟶ B :=
  D.chart.hom.appTop ≫ (Scheme.ΓSpecIso B).hom

theorem ActualAffineOpenPullbackCoordinateData.read_injective
    (D : ActualAffineOpenPullbackCoordinateData j w f k) :
    Function.Injective (D.read j w f k).hom := by
  let _ : IsIso (D.chart.hom.appTop) := (Scheme.Γ.mapIso D.chart.op).isIso_hom
  let _ : IsIso (D.read j w f k) :=
    inferInstanceAs (IsIso (D.chart.hom.appTop ≫ (Scheme.ΓSpecIso B).hom))
  exact (ConcreteCategory.bijective_of_isIso (D.read j w f k)).injective

end EPI.ActualAffineOpenPullbackCoefficient
