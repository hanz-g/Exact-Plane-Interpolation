import EPIPaperISexticActualChart

/-! Paper I §13.6: the three actual affine sextic chart rings and their normalized
coordinate maps. No assertion about their gluing or finite generation. -/
noncomputable section
open AlgebraicGeometry HomogeneousLocalization TopologicalSpace
universe u

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev FormChart (S : Type u) [CommRing S] (i : Fin 3) := Away (grade S) (forms S i)

def formRatio (S : Type u) [CommRing S] (i j : Fin 3) : FormChart S i :=
  Away.mk (grade S) (forms_grade S i) 1 (forms S j)
    (by simpa only [one_smul] using forms_grade S j)

theorem formRatio_self (S : Type u) [CommRing S] (i : Fin 3) : formRatio S i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [formRatio, Away.val_mk, HomogeneousLocalization.val_one]
  simp only [pow_one, Localization.mk_self_mk]

abbrev PlaneChart (S : Type u) [CommRing S] (i : Fin 3) := Away (planeGrade S) (planeY S i)

def literalPolynomial (S : Type u) [CommRing S] (i : Fin 3) :
    MvPolynomial (Fin 3) S →+* FormChart S i :=
  MvPolynomial.eval₂Hom (algebraMap S (FormChart S i)) (formRatio S i)

@[simp] theorem literalPolynomial_Y (S : Type u) [CommRing S] (i j : Fin 3) :
    literalPolynomial S i (planeY S j) = formRatio S i j :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp] theorem literalPolynomial_Y_self (S : Type u) [CommRing S] (i : Fin 3) :
    literalPolynomial S i (planeY S i) = 1 := by
  rw [literalPolynomial_Y, formRatio_self]

theorem literalUnit (S : Type u) [CommRing S] (i : Fin 3) :
    IsUnit (literalPolynomial S i (planeY S i)) :=
  (literalPolynomial_Y_self S i).symm ▸ isUnit_one

def literalPullback (S : Type u) [CommRing S] (i : Fin 3) : PlaneChart S i →+* FormChart S i :=
  Away.lift (planeGrade S) (literalPolynomial S i) (literalUnit S i)

def literalTargetRatio (S : Type u) [CommRing S] (i j : Fin 3) : PlaneChart S i :=
  Away.mk (planeGrade S) (planeY_grade S i) 1 (planeY S j)
    (by simpa only [one_smul] using planeY_grade S j)

theorem literalPullback_ratio_exact (S : Type u) [CommRing S] (i j : Fin 3) :
    literalPullback S i (literalTargetRatio S i j) = formRatio S i j := by
  have h := away_ratio_mul (planeGrade S) (literalPolynomial S i) (literalUnit S i)
    (a := planeY S j) (planeY_grade S i) (by simpa only [one_smul] using planeY_grade S j)
  change literalPullback S i (literalTargetRatio S i j) *
    literalPolynomial S i (planeY S i) = literalPolynomial S i (planeY S j) at h
  rw [literalPolynomial_Y_self, mul_one, literalPolynomial_Y] at h
  exact h

theorem literalPolynomial_A (S : Type u) [CommRing S] :
    literalPolynomial S 0 = chartPolynomial S := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have hSource : literalPolynomial S 0 (MvPolynomial.C r) =
        algebraMap S (FormChart S 0) r :=
      MvPolynomial.eval₂Hom_C (algebraMap S (FormChart S 0)) (formRatio S 0) r
    have hTarget : chartPolynomial S (MvPolynomial.C r) =
        algebraMap S (FormChart S 0) r :=
      MvPolynomial.eval₂Hom_C (algebraMap S (SrcA S)) (chartCoordinates S) r
    exact Eq.trans hSource (Eq.symm hTarget)
  · intro j
    change literalPolynomial S 0 (planeY S j) = chartPolynomial S (planeY S j)
    rw [literalPolynomial_Y, chartPolynomial_Y]
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl | rfl | rfl
    · exact formRatio_self S 0
    · rfl
    · rfl

private theorem lift_chart_congr {S : Type u} [CommRing S]
    {f g : MvPolynomial (Fin 3) S →+* SrcA S}
    (h : f = g) (hf : IsUnit (f (planeY S 0))) (hg : IsUnit (g (planeY S 0))) :
    Away.lift (planeGrade S) f hf = Away.lift (planeGrade S) g hg := by
  subst g
  rfl

/-- The A member is the original pullback, not just an isomorphic map. -/
theorem literalPullback_A (S : Type u) [CommRing S] :
    literalPullback S 0 = chartPullback S :=
  lift_chart_congr (literalPolynomial_A S) (literalUnit S 0) (targetDenom S)

/-- Source open inclusion for the same literal denominator used in 'literalPullback'. -/
def literalSourceChartInclusion (S : Type u) [CommRing S] (i : Fin 3) :
    Spec (CommRingCat.of (FormChart S i)) ⟶ Proj (grade S) :=
  Proj.awayι (grade S) (forms S i) (forms_grade S i) (by decide : 0 < (6 : ℕ))

instance literalSourceChartInclusion_isOpenImmersion (S : Type u) [CommRing S] (i : Fin 3) :
    IsOpenImmersion (literalSourceChartInclusion S i) := by
  change IsOpenImmersion (Proj.awayι (grade S) (forms S i) (forms_grade S i) (by decide : 0 < (6 : ℕ)))
  infer_instance

theorem literalSourceChart_cover (S : Type u) [CommRing S] :
    (⨆ i : Fin 3, (literalSourceChartInclusion S i).opensRange) = ⊤ := by
  have h (i : Fin 3) :
      (literalSourceChartInclusion S i).opensRange = Proj.basicOpen (grade S) (forms S i) :=
    Proj.opensRange_awayι (grade S) (forms S i) (forms_grade S i) (by decide : 0 < (6 : ℕ))
  simp only [h]
  exact sextic_basicOpen_cover S

end EPIPaperISexticProj
