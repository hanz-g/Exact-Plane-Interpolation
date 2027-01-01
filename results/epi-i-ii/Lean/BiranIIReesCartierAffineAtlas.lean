import BiranIIReesClosedIdealGamma
import BiranIIReesChartPrincipal
import BiranIIProjField

/-! The actual ideal sheaf of the closed inverse image of a Rees-center has an affine open atlas
of regular principal equations. This expresses the effective Cartier condition on the scheme,
independently of any module-sheaf API. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

/-- An affine atlas of effective Cartier equations for the actual closed ideal sheaf. -/
def HasRegularPrincipalAtlas {X : Scheme.{u}} (J : X.IdealSheafData) : Prop :=
  ∃ (ι : Type u) (U : ι → X.affineOpens), (⨆ i, (U i).val) = ⊤ ∧
    ∀ i, ∃ g : Γ(X, (U i).val), IsRegular g ∧ J.ideal (U i) = Ideal.span {g}

theorem actualReesExtendedPower_chart_map (n : ℕ) (t : actualReesIndex I) :
    ((actualReesExtendedPower I n).ideal (reesPrincipalAffineOpens I t)).map
      (reesAffineCoord I t).toRingHom =
    Ideal.span {algebraMap A (actualReesChart I t) t.val ^ n} := by
  let a₀ : A →+* Γ(Proj (ReesG I), ⊤) := algebraMap A (reesProjGamma I)
  let ρ := affineChartRestrict (reesPrincipalAffineOpens I) t
  let e := reesAffineCoord I t
  have hρ : e.toRingHom.comp ρ = (actualReesProjRead I t).toRingHom :=
    (projChartStructureRead_eq_restriction (ReesG I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)).symm
  have ha : (e.toRingHom.comp ρ).comp a₀ = algebraMap A (actualReesChart I t) := by
    rw [hρ]
    exact RingHom.ext ((actualReesProjRead I t).commutes)
  change (((schemeExtendedIdeal a₀ (I ^ n)).ideal (reesPrincipalAffineOpens I t)).map e.toRingHom) = _
  rw [schemeExtendedIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
  change (((I ^ n).map a₀).map ρ).map e.toRingHom = _
  rw [Ideal.map_map, Ideal.map_map, ha]
  exact actualReesChart_power_principal I t n

variable [IsDomain A]

theorem actualReesExtendedPower_regularPrincipal (n : ℕ) :
    HasRegularPrincipalAtlas (actualReesExtendedPower I n) := by
  refine ⟨actualReesIndex I, reesPrincipalAffineOpens I, nonzero_rees_charts_cover I, ?_⟩
  intro t
  let e := reesAffineCoord I t
  let g := algebraMap A (actualReesChart I t) t.val ^ n
  have : IsDomain (actualReesChart I t) :=
    Function.Injective.isDomain (projFieldMap I (FractionRing A) t)
      (projFieldMap_injective I (FractionRing A) t)
  have : IsDomain Γ(Proj (ReesG I), (reesPrincipalAffineOpens I t).val) :=
    Function.Injective.isDomain e e.injective
  have hg : g ≠ 0 := pow_ne_zero _ (actualReesChart_generator_ne_zero I t)
  have he : e.symm g ≠ 0 := by
    intro hz
    apply hg
    exact (e.apply_symm_apply g).symm.trans (by rw [hz, map_zero])
  refine ⟨e.symm g, IsRegular.of_ne_zero he, ?_⟩
  apply e.idealComapOrderIso.symm.injective
  change ((actualReesExtendedPower I n).ideal (reesPrincipalAffineOpens I t)).map e.toRingHom =
    (Ideal.span {e.symm g}).map e.toRingHom
  rw [Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {e (e.symm g)}
  rw [e.apply_symm_apply]
  exact actualReesExtendedPower_chart_map I n t

end
end BiranII
