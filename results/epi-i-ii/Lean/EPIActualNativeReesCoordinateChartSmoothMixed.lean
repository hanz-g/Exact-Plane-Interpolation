import BiranIINativeReesCoordinateTensorNormalized
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The true homogeneous Rees chart is smooth of the polynomial relative
dimension over the same coefficient ring. The exact native scalar readback
identifies the ground composition, so the étale comparison is not merely an
unrelated smooth affine model. Applied to the first threefold charts with
σ = Option (Fin 2), and the second centered graph charts with σ = Fin 2. -/
namespace EPI.ActualNativeReesCoordinateChartSmoothMixed
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open BiranII.NativeReesCoordinateTensorNormalized
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_rees_coordinate_chart_smooth_over_ground_mixed
    {σ : Type v} {k S : Type (max u v)} [Finite σ] [CommRing k] [CommRing S]
    (F : MvPolynomial σ k →+* S) (J : Ideal S)
    (hx : ∀ a : σ, F (MvPolynomial.X a) ∈ J) (a : σ)
    (d : FixedTensorCoordinateChart F
      (algebraMap S (Away (grade J) (monomialDegreeOne (hx a))))
      (TauCeti.coordinateBlowupSubst (R := k) (Set.univ : Set σ) a).toRingHom) :
    SmoothOfRelativeDimension (Nat.card σ)
      (Spec.map (CommRingCat.ofHom
        ((algebraMap S (Away (grade J) (monomialDegreeOne (hx a)))).comp
          (F.comp (MvPolynomial.C : k →+* MvPolynomial σ k))))) := by
  let P := MvPolynomial σ k
  let H := Away (grade J) (monomialDegreeOne (hx a))
  let c : S →+* H := algebraMap S H
  let C : k →+* P := MvPolynomial.C
  change SmoothOfRelativeDimension (Nat.card σ)
    (Spec.map (CommRingCat.ofHom (c.comp (F.comp C))))
  have hScalar : c.comp (F.comp C) = d.η.comp C := by
    apply RingHom.ext
    intro r
    exact (native_rees_tensor_coordinate_scalar F J hx a d r).symm
  rw [hScalar, CommRingCat.ofHom_comp, Spec.map_comp]
  let _ : Etale (Spec.map (CommRingCat.ofHom d.η)) := d.étale
  let _ : SmoothOfRelativeDimension 0 (Spec.map (CommRingCat.ofHom d.η)) := inferInstance
  let _ : SmoothOfRelativeDimension (Nat.card σ) (Spec.map (CommRingCat.ofHom C)) := by
    change SmoothOfRelativeDimension (Nat.card σ)
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* P)))
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card σ))]
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    simp_rw [ConcreteCategory.hom_ofHom, ← MvPolynomial.algebraMap_eq,
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k σ
  let f := Spec.map (CommRingCat.ofHom d.η) ≫ Spec.map (CommRingCat.ofHom C)
  change SmoothOfRelativeDimension (Nat.card σ) f
  have hComp : SmoothOfRelativeDimension (0 + Nat.card σ) f := by
    dsimp only [f]
    infer_instance
  exact Eq.mp (congrArg (fun n : ℕ => SmoothOfRelativeDimension n f)
    (Nat.zero_add (Nat.card σ))) hComp

end
end EPI.ActualNativeReesCoordinateChartSmoothMixed
