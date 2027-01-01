import BiranIIAffineBaseChangeMaps

/-! The inverse laws for the canonical maps, as a genuine algebra
equivalence of one localized affine Rees chart. -/
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A] [IsDomain A]
  (I : Ideal A) (a s : A) (ha : a ∈ I) (ha0 : a ≠ 0) (hs0 : s ≠ 0)

theorem affineChartChange_forward_base (z : Localization.Away s) :
    affineChartChange_forward I a s ha ha0 hs0
      (algebraMap (Localization.Away s) (affineChartChangeSource I a s) z) =
    algebraMap (Localization.Away s) (affineChartChangeTarget I a s) z := by
  let T := affineChartChangeSource I a s
  let D := affineChartChangeTarget I a s
  let S := Localization.Away s
  let f := affineChartChange_forward I a s ha ha0 hs0
  have heq : f.toRingHom.comp (affineChartChangeSourceBase I a s) = algebraMap S D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro x
    change f (affineChartChangeSourceBase I a s (algebraMap A S x)) =
      affineChartChangeTargetCoeff I a s x
    exact (congrArg f (affineChartChangeSourceBase_apply I a s x)).trans (f.commutes x)
  exact RingHom.congr_fun heq z

def affineChartChange_forwardOverBase :
    affineChartChangeSource I a s →ₐ[Localization.Away s] affineChartChangeTarget I a s where
  toRingHom := (affineChartChange_forward I a s ha ha0 hs0).toRingHom
  commutes' := affineChartChange_forward_base I a s ha ha0 hs0

theorem affineChartChange_back_on_old :
    ((affineChartChange_targetToSource I a s ha ha0 hs0).restrictScalars A).comp
      (affineChartChange_oldToTarget I a s ha ha0 hs0) =
      IsScalarTower.toAlgHom A (affineChartRing I a) (affineChartChangeSource I a s) := by
  let := affineChartChange_source_domain I a s ha0 hs0
  apply Ideal.affineBlowup_algHom_ext (S := Localization.Away a)
  apply (IsRegular.of_ne_zero ?_).left
  intro h
  exact ha0 (affineChartChange_source_coeff_injective I a s ha0 hs0 (h.trans (map_zero _).symm))

theorem affineChartChange_forward_comp_back :
    (affineChartChange_forwardOverBase I a s ha ha0 hs0).comp
      (affineChartChange_targetToSource I a s ha ha0 hs0) =
      AlgHom.id (Localization.Away s) (affineChartChangeTarget I a s) := by
  let S := Localization.Away s
  let D := affineChartChangeTarget I a s
  let := IsLocalization.Away.isDomain (S := S) hs0
  let := affineChartChange_target_domain I a s ha0 hs0
  let aS := algebraMap A S a
  have haS : aS ≠ 0 := by
    intro h
    exact ha0 (affineChartChange_away_coeff_injective s hs0 (h.trans (map_zero _).symm))
  apply Ideal.affineBlowup_algHom_ext (A := S) (a := aS) (S := Localization.Away aS)
  apply (IsRegular.of_ne_zero ?_).left
  intro h
  exact haS (affineChartChange_chart_coeff_injective (affineChartChangeIdeal I s) aS haS
    (h.trans (map_zero _).symm))

theorem affineChartChange_back_comp_forward :
    (affineChartChange_targetToSource I a s ha ha0 hs0).comp
      (affineChartChange_forwardOverBase I a s ha ha0 hs0) =
      AlgHom.id (Localization.Away s) (affineChartChangeSource I a s) := by
  let T := affineChartChangeSource I a s
  let C := affineChartRing I a
  let f := affineChartChange_forward I a s ha ha0 hs0
  let g := affineChartChange_targetToSource I a s ha ha0 hs0
  have hh : g.toRingHom.comp f.toRingHom = RingHom.id T := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A C s))
    apply RingHom.ext
    intro x
    change g (f (algebraMap C T x)) = algebraMap C T x
    rw [affineChartChange_forward_on_old I a s ha ha0 hs0]
    exact DFunLike.congr_fun (affineChartChange_back_on_old I a s ha ha0 hs0) x
  exact AlgHom.ext (RingHom.congr_fun hh)

def affineChartChange_equiv :
    affineChartChangeSource I a s ≃ₐ[Localization.Away s] affineChartChangeTarget I a s :=
  AlgEquiv.ofAlgHom (affineChartChange_forwardOverBase I a s ha ha0 hs0)
    (affineChartChange_targetToSource I a s ha ha0 hs0)
    (affineChartChange_forward_comp_back I a s ha ha0 hs0)
    (affineChartChange_back_comp_forward I a s ha ha0 hs0)

theorem affineChartChange_equiv_apply_old (x : affineChartRing I a) :
    affineChartChange_equiv I a s ha ha0 hs0
      (algebraMap (affineChartRing I a) (affineChartChangeSource I a s) x) =
      affineChartChange_oldToTarget I a s ha ha0 hs0 x :=
  affineChartChange_forward_on_old I a s ha ha0 hs0 x

end
end BiranII
