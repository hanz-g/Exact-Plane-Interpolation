import EPIPaperICobleSecondBlowupNativeOverlap
import BiranIIActualReesProjection
import BiranIISurjectiveKernelSquare

/-! Real centre pullback on the genuine native second Rees charts. The
quotient ideal is the native chart generator, and the two quotient
restrictions land in the same quotient of the genuine native overlap. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII HomogeneousLocalization
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

abbrev nativeExceptionalIdeal (t : actualReesIndex I) : Ideal (actualReesChart I t) :=
  Ideal.span (Set.singleton (algebraMap A (actualReesChart I t) t.val))

abbrev nativeExceptionalChartRing (t : actualReesIndex I) :=
  actualReesChart I t ⧸ nativeExceptionalIdeal I t

abbrev nativeExceptionalChartQuotient (t : actualReesIndex I) :
    actualReesChart I t →+* nativeExceptionalChartRing I t :=
  Ideal.Quotient.mk (nativeExceptionalIdeal I t)

def nativeExceptionalChartBase (t : actualReesIndex I) :
    A ⧸ I →+* nativeExceptionalChartRing I t :=
  Ideal.quotientMap (nativeExceptionalIdeal I t) (algebraMap A (actualReesChart I t))
    (Ideal.map_le_iff_le_comap.mp (actualReesChart_ideal_principal I t).le)

/-- The same native projection after actual degree-one chart inclusion,
with the centre quotient on the bottom and the principal quotient on top. -/
theorem nativeExceptionalChart_isPullback (t : actualReesIndex I) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t)))
      (Spec.map (CommRingCat.ofHom (nativeExceptionalChartBase I t)))
      (Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I t)
        (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one ≫
          BiranII.reesProjToBaseSpec I)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  let B := actualReesChart I t
  let f : A →+* B := algebraMap A B
  let qA := Ideal.Quotient.mk I
  let qB := nativeExceptionalChartQuotient I t
  let k := nativeExceptionalChartBase I t
  have comm : qB.comp f = k.comp qA :=
    (Ideal.quotientMap_comp_mk
      (Ideal.map_le_iff_le_comap.mp (actualReesChart_ideal_principal I t).le)).symm
  have hker : (RingHom.ker qA).map f = RingHom.ker qB := by
    change (RingHom.ker (Ideal.Quotient.mk I)).map f =
      RingHom.ker (Ideal.Quotient.mk (nativeExceptionalIdeal I t))
    rw [Ideal.mk_ker, Ideal.mk_ker]
    exact actualReesChart_ideal_principal I t
  let p : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one ≫
        BiranII.reesProjToBaseSpec I
  have hp : p = Spec.map (CommRingCat.ofHom f) :=
    reesActualChart_awayι_projToBaseSpec I t
  let P (z : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) : Prop :=
    IsPullback (Spec.map (CommRingCat.ofHom qB)) (Spec.map (CommRingCat.ofHom k))
      z (Spec.map (CommRingCat.ofHom qA))
  have hSpec : P (Spec.map (CommRingCat.ofHom f)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _
      (BiranII.SurjectiveKernelSquare.isPushout_of_surjective_ker_map
        f qA qB k Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective comm hker)
  exact (congrArg P hp).mpr hSpec

variable (t s : actualReesIndex I)

/-- The common ring is the actual native overlap with the left extended
exceptional ideal divided out. The right extended ideal is the same. -/
abbrev nativeExceptionalOverlapIdeal : Ideal (reesOverlap I t s) :=
  (nativeExceptionalIdeal I t).map (reesOverlapLeftRing I t s)

theorem nativeOverlapCoeff_comp :
    (reesOverlapLeftRing I t s).comp (algebraMap A (actualReesChart I t)) =
      (cobleSecondNativeOverlapRight I t s).comp (algebraMap A (actualReesChart I s)) := by
  apply RingHom.ext
  intro x
  have hl :
      reesOverlapLeftRing I t s (algebraMap A (actualReesChart I t) x) =
        @algebraMap A (reesOverlap I t s) _ _
          (HomogeneousLocalization.algebra (R := A) (reesAlgebra.grade I)
            (Submonoid.powers (actualReesMonomial I t * actualReesMonomial I s))) x :=
    HomogeneousLocalization.awayMap_algebraMap (R := A)
      (reesAlgebra.monomialDegreeOne_mem_grade s.property.1) rfl x
  exact hl.trans (cobleSecondNativeOverlap_right_coeff I t s x).symm

theorem nativeExceptionalOverlap_rightIdeal :
    (nativeExceptionalIdeal I s).map (cobleSecondNativeOverlapRight I t s) =
      nativeExceptionalOverlapIdeal I t s := by
  let f : A →+* actualReesChart I t := algebraMap A (actualReesChart I t)
  let g : A →+* actualReesChart I s := algebraMap A (actualReesChart I s)
  let l := reesOverlapLeftRing I t s
  let r := cobleSecondNativeOverlapRight I t s
  change (nativeExceptionalIdeal I s).map r = (nativeExceptionalIdeal I t).map l
  calc
    _ = (I.map g).map r := congrArg (fun J : Ideal (actualReesChart I s) => J.map r)
      (actualReesChart_ideal_principal I s).symm
    _ = I.map (r.comp g) := Ideal.map_map g r
    _ = I.map (l.comp f) := congrArg (fun f₀ : A →+* reesOverlap I t s => I.map f₀)
      (nativeOverlapCoeff_comp I t s).symm
    _ = (I.map f).map l := (Ideal.map_map f l).symm
    _ = _ := congrArg (fun J : Ideal (actualReesChart I t) => J.map l)
      (actualReesChart_ideal_principal I t)

def nativeExceptionalOverlapLeft :
    nativeExceptionalChartRing I t →+* (reesOverlap I t s ⧸ nativeExceptionalOverlapIdeal I t s) :=
  Ideal.quotientMap (nativeExceptionalOverlapIdeal I t s) (reesOverlapLeftRing I t s)
    (Ideal.map_le_iff_le_comap.mp le_rfl)

def nativeExceptionalOverlapRight :
    nativeExceptionalChartRing I s →+* (reesOverlap I t s ⧸ nativeExceptionalOverlapIdeal I t s) :=
  Ideal.quotientMap (nativeExceptionalOverlapIdeal I t s) (cobleSecondNativeOverlapRight I t s)
    (Ideal.map_le_iff_le_comap.mp (nativeExceptionalOverlap_rightIdeal I t s).le)

theorem nativeExceptionalOverlap_quotient_ratios_mul :
    nativeExceptionalOverlapLeft I t s
        (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) *
      nativeExceptionalOverlapRight I t s
        (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) = 1 := by
  let Q := Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)
  have hL :
      nativeExceptionalOverlapLeft I t s
        (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) =
      Q (reesOverlapLeftRing I t s (reesChartRatio I t s)) := by
    unfold nativeExceptionalOverlapLeft nativeExceptionalChartQuotient Q
    exact Ideal.quotientMap_mk
  have hR :
      nativeExceptionalOverlapRight I t s
        (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) =
      Q (cobleSecondNativeOverlapRight I t s (reesChartRatio I s t)) := by
    unfold nativeExceptionalOverlapRight nativeExceptionalChartQuotient Q
    exact Ideal.quotientMap_mk
  rw [hL, hR]
  exact ((Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)).map_mul
      (reesOverlapLeftRing I t s (reesChartRatio I t s))
      (cobleSecondNativeOverlapRight I t s (reesChartRatio I s t))).symm.trans
    ((congrArg (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s))
      (cobleSecondNativeOverlap_ratios_mul I t s)).trans (map_one _))

end EPIPaperI.CobleSecondBlowupChart
