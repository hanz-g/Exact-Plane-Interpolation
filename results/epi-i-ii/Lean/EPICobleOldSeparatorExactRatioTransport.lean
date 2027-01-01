import EPICobleReesSeparatorCutEquiv
import BiranIIReesOverlapLocalization

/-! In the exact separator chart equivalence, replacing BOTH radial
indices by s times the marked coordinates leaves their ratio unchanged.
The same equivalence maps the original radius ideal to the marked radius
ideal, with no choice of a new plane point or coordinate. -/
noncomputable section
namespace EPI.CobleReesSeparatorCut
open BiranII HomogeneousLocalization
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem coeff_times_native_ratio (J : Ideal R) (t u₁ : actualReesIndex J) :
    algebraMap R (actualReesChart J t) t.val * reesChartRatio J t u₁ =
      algebraMap R (actualReesChart J t) u₁.val := by
  let S := Localization.Away t.val
  let B := J.affineBlowup t.val S
  let E : actualReesChart J t ≃ₐ[R] B := reesAlgebra.awayEquivAffineBlowup S t.property.1
  let r := Away.mk (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne_mem_grade t.property.1)
    1 (actualReesMonomial J u₁) (by simpa only [one_nsmul] using
      reesAlgebra.monomialDegreeOne_mem_grade u₁.property.1)
  have hr : reesChartRatio J t u₁ = r := by
    unfold reesChartRatio r
    simp only [Away.isLocalizationElem,pow_one]
    rfl
  have hE : (E (reesChartRatio J t u₁) : S) = TauCeti.Localization.divBy u₁.val t.val := by
    rw [hr]
    exact congrArg Subtype.val
      (reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne S t.property.1 u₁.property.1)
  apply E.injective
  rw [map_mul,E.commutes,E.commutes]
  apply Subtype.ext
  change algebraMap R S t.val * (E (reesChartRatio J t u₁) : S) = algebraMap R S u₁.val
  rw [hE]
  exact TauCeti.Localization.algebraMap_mul_divBy (S := S) u₁.val t.val

variable {I P : Ideal R} {a : actualReesIndex I} {b : actualReesIndex P} {s : R}

theorem original_separator_compare_literal_ratio (H : Comparison I P a b s)
    (a' : actualReesIndex I) (b' : actualReesIndex P) (h : a'.val = s*b'.val) :
    compareEquiv H (includeChart I a s (reesChartRatio I a a')) =
      includeChart P b s (reesChartRatio P b b') := by
  let E := compareEquiv H
  let F := includeChart I a s
  let G := includeChart P b s
  let c := coefficient P b s
  let r := E (F (reesChartRatio I a a'))
  let r' := G (reesChartRatio P b b')
  have hr : c a.val * r = c a'.val := by
    have hh := congrArg (E.toRingHom.comp F) (coeff_times_native_ratio I a a')
    rw [map_mul] at hh
    change E (coefficient I a s a.val) * r = E (coefficient I a s a'.val) at hh
    exact (congrArg (fun x : Cut P b s => x*r) (compareEquiv_coeff H a.val).symm).trans
      (hh.trans (compareEquiv_coeff H a'.val))
  have hr' : c b.val * r' = c b'.val := by
    have hh := congrArg G (coeff_times_native_ratio P b b')
    rw [map_mul] at hh
    exact hh
  have hu := coefficient_unit P b s
  have he : c b.val * r = c b.val * r' := by
    apply hu.mul_left_cancel
    calc
      c s * (c b.val * r) = c a.val * r := by
        rw [← mul_assoc,← map_mul,← H.generator_eq]
      _ = c a'.val := hr
      _ = c s * (c b.val * r') := by rw [h,map_mul,hr']
  exact (coefficient_regular P b s b.val H.separator_ne b.property.2) he

theorem original_separator_compare_same_radius_ideal (H : Comparison I P a b s) :
    (Ideal.span (Set.singleton (coefficient I a s a.val))).map (compareEquiv H).toRingHom =
      Ideal.span (Set.singleton (coefficient P b s b.val)) := by
  let c := coefficient P b s
  let x := coefficient I a s a.val
  let f := (compareEquiv H).toRingHom
  have h₀ : Ideal.map f (Ideal.span (Set.singleton x)) = Ideal.span (Set.singleton (f x)) :=
    (Ideal.map_span f (Set.singleton x)).trans
      (congrArg Ideal.span (Set.image_singleton (f := ⇑f) (a := x)))
  exact h₀.trans ((congrArg (fun y => Ideal.span (Set.singleton y)) (compareEquiv_coeff H a.val)).trans (by
    change Ideal.span (Set.singleton (c a.val)) = Ideal.span (Set.singleton (c b.val))
    rw [H.generator_eq,map_mul]
    exact Ideal.span_singleton_mul_left_unit (coefficient_unit P b s) (c b.val)))

end EPI.CobleReesSeparatorCut
