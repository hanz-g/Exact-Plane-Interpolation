import BiranIIAffineBaseChangeFrame

/-! Canonical forward and reverse maps for the actual affine chart rings. -/
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (a s : A)

theorem affineChartChange_source_ideal (ha : a ∈ I) :
    I.map (affineChartChangeSourceCoeff I a s) =
      Ideal.span {affineChartChangeSourceCoeff I a s a} := by
  let C := affineChartRing I a
  let T := affineChartChangeSource I a s
  let f : A →+* C := algebraMap A C
  let g : C →+* T := algebraMap C T
  change I.map (g.comp f) = Ideal.span {g (f a)}
  rw [← Ideal.map_map f g,
    Ideal.map_algebraMap_affineBlowup (S := Localization.Away a) ha,
    Ideal.map_span, Set.image_singleton]

theorem affineChartChange_target_ideal (ha : a ∈ I) :
    I.map (affineChartChangeTargetCoeff I a s) =
      Ideal.span {affineChartChangeTargetCoeff I a s a} := by
  let S := Localization.Away s
  let D := affineChartChangeTarget I a s
  let f : A →+* S := algebraMap A S
  let g : S →+* D := algebraMap S D
  have hj : f a ∈ affineChartChangeIdeal I s := Ideal.mem_map_of_mem f ha
  change I.map (g.comp f) = Ideal.span {g (f a)}
  rw [← Ideal.map_map f g]
  exact Ideal.map_algebraMap_affineBlowup (S := Localization.Away (f a)) hj

theorem affineChartChange_source_after_ideal (ha : a ∈ I) :
    (affineChartChangeIdeal I s).map (affineChartChangeSourceBase I a s) =
      Ideal.span {affineChartChangeSourceBase I a s (algebraMap A (Localization.Away s) a)} := by
  let f : A →+* Localization.Away s := algebraMap A (Localization.Away s)
  let g := affineChartChangeSourceBase I a s
  have hc : g.comp f = affineChartChangeSourceCoeff I a s :=
    RingHom.ext (affineChartChangeSourceBase_apply I a s)
  change (I.map f).map g = Ideal.span {g (f a)}
  rw [Ideal.map_map, hc]
  exact (affineChartChange_source_ideal I a s ha).trans
    (congrArg (fun z => Ideal.span {z}) (affineChartChangeSourceBase_apply I a s a).symm)

variable [IsDomain A] (ha : a ∈ I) (ha0 : a ≠ 0) (hs0 : s ≠ 0)

def affineChartChange_oldToTarget :
    affineChartRing I a →ₐ[A] affineChartChangeTarget I a s := by
  let := affineChartChange_target_domain I a s ha0 hs0
  have hne : affineChartChangeTargetCoeff I a s a ≠ 0 := by
    intro h
    exact ha0 (affineChartChange_target_coeff_injective I a s ha0 hs0 (h.trans (map_zero _).symm))
  exact Ideal.affineBlowupLift I a (Localization.Away a)
    (affineChartChange_target_ideal I a s ha).le (IsRegular.of_ne_zero hne).left

def affineChartChange_targetToSource :
    affineChartChangeTarget I a s →ₐ[Localization.Away s] affineChartChangeSource I a s := by
  let := affineChartChange_source_domain I a s ha0 hs0
  let f : A →+* Localization.Away s := algebraMap A (Localization.Away s)
  have hne : affineChartChangeSourceBase I a s (f a) ≠ 0 := by
    intro h
    have h' := (affineChartChangeSourceBase_apply I a s a).symm.trans h
    exact ha0 (affineChartChange_source_coeff_injective I a s ha0 hs0 (h'.trans (map_zero _).symm))
  exact Ideal.affineBlowupLift (affineChartChangeIdeal I s) (f a) (Localization.Away (f a))
    (affineChartChange_source_after_ideal I a s ha).le (IsRegular.of_ne_zero hne).left

omit [IsDomain A] in
theorem affineChartChange_target_s_isUnit :
    IsUnit (affineChartChangeTargetCoeff I a s s) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).map
    (algebraMap (Localization.Away s) (affineChartChangeTarget I a s))

theorem affineChartChange_oldToTarget_s_isUnit :
    IsUnit (affineChartChange_oldToTarget I a s ha ha0 hs0 (algebraMap A (affineChartRing I a) s)) := by
  rw [(affineChartChange_oldToTarget I a s ha ha0 hs0).commutes]
  exact affineChartChange_target_s_isUnit I a s

def affineChartChange_forward :
    affineChartChangeSource I a s →ₐ[A] affineChartChangeTarget I a s :=
  IsLocalization.Away.liftAlgHom (algebraMap A (affineChartRing I a) s)
    (affineChartChange_oldToTarget_s_isUnit I a s ha ha0 hs0)

theorem affineChartChange_forward_on_old (x : affineChartRing I a) :
    affineChartChange_forward I a s ha ha0 hs0
      (algebraMap (affineChartRing I a) (affineChartChangeSource I a s) x) =
        affineChartChange_oldToTarget I a s ha ha0 hs0 x :=
  IsLocalization.Away.lift_eq
    (g := (affineChartChange_oldToTarget I a s ha ha0 hs0).toRingHom)
    (algebraMap A (affineChartRing I a) s)
    (affineChartChange_oldToTarget_s_isUnit I a s ha ha0 hs0) x

end
end BiranII
