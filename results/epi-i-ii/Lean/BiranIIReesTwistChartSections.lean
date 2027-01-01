import BiranIIReesDivisorTwistSections
import BiranIIAffineIdealTrivialization
import BiranIIProjField
import BiranIIReesChartPrincipal

/-! The negative twist on each Rees principal chart at the level of sections. This does not assert an isomorphism of sheaf restrictions. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry Scheme.Modules
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

def exceptionalIdealChartGenerator (n : ℕ) (t : actualReesIndex I) :
    Γ(Proj (ReesG I), reesPrincipalAffineOpens I t) :=
  (reesAffineCoord I t).symm (algebraMap A (actualReesChart I t) t.val ^ n)

theorem exceptionalIdealChartGenerator_spans (n : ℕ) (t : actualReesIndex I) :
    (reesExceptionalIdealPower I n).ideal (reesPrincipalAffineOpens I t) =
      Ideal.span {exceptionalIdealChartGenerator I n t} := by
  let e := reesAffineCoord I t
  have h : reesExceptionalIdealPower I n = actualReesExtendedPower I n :=
    (actualReesExtendedPower_eq_pow I n).symm
  rw [h]
  apply e.idealComapOrderIso.symm.injective
  change ((actualReesExtendedPower I n).ideal (reesPrincipalAffineOpens I t)).map e.toRingHom =
    (Ideal.span {exceptionalIdealChartGenerator I n t}).map e.toRingHom
  rw [Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {e (e.symm (algebraMap A (actualReesChart I t) t.val ^ n))}
  rw [e.apply_symm_apply]
  exact actualReesExtendedPower_chart_map I n t

variable [IsDomain A]

theorem exceptionalIdealChartGenerator_regular (n : ℕ) (t : actualReesIndex I) :
    IsRightRegular (exceptionalIdealChartGenerator I n t) := by
  let e := reesAffineCoord I t
  let g := algebraMap A (actualReesChart I t) t.val ^ n
  have : IsDomain (actualReesChart I t) :=
    Function.Injective.isDomain (projFieldMap I (FractionRing A) t)
      (projFieldMap_injective I (FractionRing A) t)
  have : IsDomain Γ(Proj (ReesG I), (reesPrincipalAffineOpens I t).val) :=
    Function.Injective.isDomain e e.injective
  have hg : g ≠ 0 := pow_ne_zero _ (actualReesChart_generator_ne_zero I t)
  have hgen : e.symm g ≠ 0 := by
    intro hz
    apply hg
    exact (e.apply_symm_apply g).symm.trans (by rw [hz, map_zero])
  exact (IsRegular.of_ne_zero hgen).right

def reesExceptionalTwistChartSections (n : ℕ) (t : actualReesIndex I) :
    Γ(Proj (ReesG I), reesPrincipalAffineOpens I t) ≃ₗ[Γ(Proj (ReesG I), reesPrincipalAffineOpens I t)]
      Γ(reesExceptionalIdealModule I n, (reesPrincipalAffineOpens I t).val) :=
  affineIdealTrivialization (reesExceptionalIdealPower I n) (reesPrincipalAffineOpens I t)
    (exceptionalIdealChartGenerator I n t) (exceptionalIdealChartGenerator_spans I n t)
    (exceptionalIdealChartGenerator_regular I n t)

end
end BiranII
