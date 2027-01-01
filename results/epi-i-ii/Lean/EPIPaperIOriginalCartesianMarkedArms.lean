import EPIPaperIOriginalChartZeroAffineReesConsumer

/-! Give the existing H⁰ consumers exactly what follows from the two
original Cartesian squares: the marked full-X₀ comparison over the
original plane, and the off-marked restriction iso on the same π. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalCartesianMarkedArms

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalChartZeroAffineReesConsumer

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The named original marked square reconstructs the required iso with
its original arrow, rather than just an iso of the two underlying schemes. -/
theorem original_marked_chart_over_plane_from_cartesian
    {K : Type u} [Field K] {Y : Scheme.{u}} {ι : Type*}
    (π : Y ⟶ originalPlane K) (p : ι → K × K)
    (j : affineRees p ⟶ Y)
    (h : IsPullback (affineπ p ≫ (originalX₀ChartIso K).inv) j (originalOpen K).ι π) :
    ∃ e : (π ⁻¹ᵁ originalOpen K).toScheme ≅ affineRees p,
      affineIntoOriginal π p e = j ∧
      affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K := by
  let U := originalOpen K
  let W := π ⁻¹ᵁ U
  let hNative := isPullback_morphismRestrict π U
  let e := hNative.isoIsPullback _ _ h
  have hj : e.inv ≫ W.ι = j := hNative.isoIsPullback_inv_snd _ _ h
  have hp : (affineπ p ≫ (originalX₀ChartIso K).inv) ≫ U.ι = affineπ p ≫ parameterization K :=
    (Category.assoc _ _ _).trans
      (congrArg (fun f : affinePlane K ⟶ originalPlane K => affineπ p ≫ f)
        (parameterization_eq_inv_comp_ι K).symm)
  exact ⟨e, hj, (congrArg (fun f : affineRees p ⟶ Y => f ≫ π) hj).trans (h.w.symm.trans hp)⟩

/-- The named off-arm is literally the identity of the open over the base.
Its genuine Cartesian square identifies the actual full inverse image. -/
theorem original_off_restriction_isIso_from_cartesian
    {Y X : Scheme.{u}} (π : Y ⟶ X) (V : X.Opens)
    (k : V.toScheme ⟶ Y) (h : IsPullback (𝟙 V.toScheme) k V.ι π) :
    IsIso (π.resLE V (π ⁻¹ᵁ V) le_rfl) := by
  let hNative := isPullback_morphismRestrict π V
  let e := hNative.isoIsPullback _ _ h
  have he : e.hom = π ∣_ V :=
    (Category.comp_id e.hom).symm.trans (hNative.isoIsPullback_hom_fst _ _ h)
  rw [π.resLE_eq_morphismRestrict, ← he]
  infer_instance

end EPIPaperI.OriginalCartesianMarkedArms
