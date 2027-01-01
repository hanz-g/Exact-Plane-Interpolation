import EPIFlatParameter

/-! The reduction sequence attached to the scheme-theoretic fibre of
a flat family over a square-zero principal extension. -/
namespace EPI.ExtRow.Thickening
open AlgebraicGeometry CategoryTheory TensorProduct
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

variable {R S : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)
  (φ : R ⟶ S) (t : R)

abbrev baseScalar : R →+* Γ(X,⊤) := f.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom
abbrev closedFibre := Limits.pullback.fst f (Spec.map φ)

theorem flat_scalar [Flat f] (U : X.Opens) (hu : IsAffineOpen U) :
    ((X.presheaf.map U.leTop.op).hom.comp (baseScalar f)).Flat := by
  have a : (Scheme.ΓSpecIso R).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)
  have b := f.flat_appLE (isAffineOpen_top (Spec R)) hu (show U ≤ f ⁻¹ᵁ ⊤ from le_top)
  exact a.comp b

variable {Z : Scheme.{u}} {i : Z ⟶ X} {p : Z ⟶ Spec S}

theorem fibre_closed (h : IsPullback i p f (Spec.map φ)) (surj : Function.Surjective φ.hom) :
    IsClosedImmersion i := by
  let _ := IsClosedImmersion.spec_of_surjective φ surj
  exact MorphismProperty.of_isPullback (P:=@IsClosedImmersion) h.flip inferInstance

theorem fibre_ideal (h : IsPullback i p f (Spec.map φ)) (surj : Function.Surjective φ.hom) :
    i.ker = Scheme.IdealSheafData.ofIdealTop ((RingHom.ker φ.hom).map (baseScalar f)) := by
  let _ := IsClosedImmersion.spec_of_surjective φ surj
  rw [← h.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso,
    Scheme.Hom.ker_pullback_fst_Spec_map]

theorem flat_fibre_of_square [Flat f] (h : IsPullback i p f (Spec.map φ)) (surj : Function.Surjective φ.hom)
    (ker : RingHom.ker φ.hom = Ideal.span {t})
    (ht : Function.Exact (t * ·) (t * ·)) :
    ∃ T : Thickening (baseScalar f t) (central i), T.p = quotient i := by
  have := fibre_closed f φ h surj
  have he : i.ker =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {baseScalar f t}) := by
    rw [fibre_ideal f φ h surj,ker,Ideal.map_span,Set.image_singleton]
  obtain ⟨z,k⟩ := fibre_ker _ _ he
  have sq : t * t = 0 := (ht t).mpr ⟨1,mul_one t⟩
  refine affine_thickening _ _ ?_ z ?_ k
  · rw [← map_mul,sq,map_zero]
  · intro U hu x hx
    exact ann_of_flat _ (flat_scalar f U hu) t ht x hx

theorem flat_fibre [Flat f] (surj : Function.Surjective φ.hom)
    (ker : RingHom.ker φ.hom = Ideal.span {t})
    (ht : Function.Exact (t * ·) (t * ·)) :
    ∃ T : Thickening (baseScalar f t) (central (closedFibre f φ)), T.p = quotient (closedFibre f φ) := by
  rw [closedFibre]
  exact flat_fibre_of_square f φ t (IsPullback.of_hasPullback _ _) surj ker ht

end
end EPI.ExtRow.Thickening
