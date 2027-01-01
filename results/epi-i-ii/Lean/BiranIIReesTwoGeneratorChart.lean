import BiranIIReesOverlapLocalization

/-! For I = (f,g), the degree-one ratio on the overlap generates the left affine chart algebra. -/
namespace BiranII
open AlgebraicGeometry HomogeneousLocalization
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t v : actualReesIndex I)

def reesActualChartToAffineBlowup :
    actualReesChart I t ≃ₐ[A] I.affineBlowup t.val (Localization.Away t.val) :=
  reesAlgebra.awayEquivAffineBlowup (Localization.Away t.val) t.property.1

theorem reesActualChart_ratio_value :
    (reesActualChartToAffineBlowup I t (reesChartRatio I t v) : Localization.Away t.val) =
      TauCeti.Localization.divBy v.val t.val := by
  have h : reesChartRatio I t v =
      Away.mk (ReesG I) (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) 1
        (actualReesMonomial I v) (by simpa using reesAlgebra.monomialDegreeOne_mem_grade v.property.1) := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers (actualReesMonomial I t))
    simp only [reesChartRatio, Away.isLocalizationElem, pow_one]
  rw [h]
  exact congrArg Subtype.val (reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne
    (Localization.Away t.val) t.property.1 v.property.1)

theorem reesTwoGeneratorChart_adjoin_ratio (hI : I = Ideal.span {t.val,v.val}) :
    Algebra.adjoin A {reesChartRatio I t v} = (⊤ : Subalgebra A (actualReesChart I t)) := by
  let e := reesActualChartToAffineBlowup I t
  let B := I.affineBlowup t.val (Localization.Away t.val)
  let q : actualReesChart I t →ₐ[A] Localization.Away t.val := B.val.comp e.toAlgHom
  have hq : Function.Injective q := Subtype.val_injective.comp e.injective
  have h₀ : B = Algebra.adjoin A {TauCeti.Localization.divBy v.val t.val} := by
    change I.affineBlowup t.val (Localization.Away t.val) = _
    exact (congrArg (fun J : Ideal A => J.affineBlowup t.val (Localization.Away t.val)) hI).trans
      (Ideal.affineBlowup_span_pair_eq_adjoin t.val (Localization.Away t.val) v.val)
  have h₁ : q (reesChartRatio I t v) = TauCeti.Localization.divBy v.val t.val :=
    reesActualChart_ratio_value I t v
  have h₂ : q.range = B := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  apply Subalgebra.map_injective hq
  rw [AlgHom.map_adjoin_singleton, h₁, Algebra.map_top, h₂, h₀]

end
end BiranII
