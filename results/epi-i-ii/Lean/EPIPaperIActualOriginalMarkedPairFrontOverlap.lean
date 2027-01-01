import EPIPaperIActualOriginalFirstFrontOverlapConductor
import EPI.SeamNormalBaseAngular
import EPI.SeamMarkedPlaneGenerators

/-! Separate the already verified unsquared native conductor ideal into
its ten actual labelled pair divisors, on the same full front/binary
normalization overlap. No restriction to the off-centre open. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization Finset
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.FirstNormalNativeLine
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)

private abbrev S (i : Fin 2) := OriginalFrontConductorOverlap K e i
private abbrev D (i : Fin 2) := originalFrontConductorOverlapDehom K e i
private abbrev φ (i : Fin 2) := originalFrontConductorOverlapPlaneMap K e i
private abbrev F₀ := markedSexticForm K e 0
private abbrev B := MvPolynomial (Fin 2) K

private def binarySix (i : Fin 2) (T : B K) (hT : T ∈ markedBinaryGrade K 6) :
    ProjCoordinates.LocalizationAt K i :=
  Away.mk (markedBinaryGrade K) (ProjCoordinates.lin K i) 6 T
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hT)

private theorem binarySix_read (i : Fin 2) (T : B K) (hT : T ∈ markedBinaryGrade K 6) :
    D K e i T = originalFrontConductorOverlapFromBinary K e i (binarySix K i T hT) := by
  change originalFrontConductorOverlapFromBinary K e i
    ((ProjCoordinates.normalized K i).comp (ProjCoordinates.dehom K i) T) = _
  rw [ProjCoordinates.composite]
  have h := MvPolynomial.IsHomogeneous.aeval_awayXRatio
    ((mem_homogeneousSubmodule _ _).mp hT) i
  change aeval (TauCeti.MvPolynomial.awayXRatio (R:=K) i) T = binarySix K i T hT at h
  exact congrArg (originalFrontConductorOverlapFromBinary K e i) h

private theorem binarySix_value (i : Fin 2) (T : B K) (hT : T ∈ markedBinaryGrade K 6) :
    (D K e i T).val =
      Localization.mk (T * (F₀ K e)^6)
        (⟨(originalFrontConductorOverlapDen K e i)^6,⟨6,rfl⟩⟩ :
          Submonoid.powers (originalFrontConductorOverlapDen K e i)) := by
  rw [binarySix_read K e i T hT]
  change (awayMap (markedBinaryGrade K) (markedSexticForm_grade K e 0)
    (show originalFrontConductorOverlapDen K e i =
      (X i : B K) * F₀ K e from mul_comm _ _)
    (binarySix K i T hT)).val = _
  simp only [binarySix,HomogeneousLocalization.awayMap_mk,Away.val_mk]

/-- The actual marked point generator is read through the true front
ratio, not a chosen map of affine rings. -/
theorem actual_original_marked_pair_front_coordinate (i k : Fin 2) :
    D K e i (markedSexticForm K e k.succ) =
      D K e i (F₀ K e) * φ K e i (X k) := by
  have hidx : (0 : Fin 3).succAbove k = k.succ := by fin_cases k <;> rfl
  have hφ : φ K e i (X k) =
      originalFrontConductorOverlapFromForm K e i
        (markedSexticFormRatio K e 0 k.succ) := by
    change originalFrontConductorOverlapFromForm K e i
      (markedSexticAffineCoordinates K e 0 (X k)) = _
    rw [markedSexticAffineCoordinates,aeval_X,hidx]
  have hval : (φ K e i (X k)).val =
      Localization.mk (markedSexticForm K e k.succ * X i)
        (⟨originalFrontConductorOverlapDen K e i,⟨1,pow_one _⟩⟩ :
          Submonoid.powers (originalFrontConductorOverlapDen K e i)) := by
    rw [hφ]
    change (awayMap (markedBinaryGrade K) (ProjCoordinates.lin K i) rfl
      (markedSexticFormRatio K e 0 k.succ)).val = _
    simp only [markedSexticFormRatio,HomogeneousLocalization.awayMap_mk,Away.val_mk,pow_one]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul,binarySix_value K e i _ (markedSexticForm_grade K e 0),
    hval,binarySix_value K e i _ (markedSexticForm_grade K e k.succ),
    Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul]
  unfold originalFrontConductorOverlapDen
  ring

private theorem frontUnit (i : Fin 2) : IsUnit (D K e i (F₀ K e)) := by
  let R := originalFrontConductorOverlapFromBinary K e i
  let z := Away.isLocalizationElem (ProjCoordinates.lin K i) (markedSexticForm_grade K e 0)
  let _ : Algebra (ProjCoordinates.LocalizationAt K i) (S K e i) := R.toRingHom.toAlgebra
  have hLoc : IsLocalization.Away z (S K e i) :=
    Away.isLocalization_mul (ProjCoordinates.lin K i) (markedSexticForm_grade K e 0)
      (show originalFrontConductorOverlapDen K e i =
        (X i : B K) * F₀ K e from mul_comm _ _) one_ne_zero
  have h : IsUnit (R z) := IsLocalization.map_units (S K e i)
    (⟨z,⟨1,pow_one z⟩⟩ : Submonoid.powers z)
  have hRead : D K e i (F₀ K e) = R z := by
    have hz : binarySix K i (F₀ K e) (markedSexticForm_grade K e 0) = z := by
      simp only [binarySix,z,Away.isLocalizationElem,pow_one]
    exact (binarySix_read K e i _ (markedSexticForm_grade K e 0)).trans (congrArg R hz)
  exact hRead.symm ▸ h

/-- The literal binary quadratic of the two prescribed branches of j. -/
abbrev actualOriginalMarkedPairForm (j : Ten) : B K :=
  NormalBase.pair (point e) j

private def markImage (i : Fin 2) (j : Ten) : Ideal (S K e i) :=
  Ideal.map (φ K e i).toRingHom (ProjectiveMarks.pointIdeal (specialList e j))

private def pairImage (i : Fin 2) (j : Ten) : Ideal (S K e i) :=
  Ideal.span ({D K e i (actualOriginalMarkedPairForm K e j)} : Set (S K e i))

private theorem originRead (i : Fin 2) (j : Ten) (k : Fin 2) :
    D K e i (Image.pull (point e) (Cusp.originAt (site (point e) j) k)) =
      D K e i (F₀ K e) * φ K e i (ProjectiveMarks.delta (specialList e j) k) := by
  let c := specialList e j k
  have hC : D K e i (Image.pull (point e) (C c)) = φ K e i (C c) :=
    (((D K e i).comp (Image.pull (point e))).commutes c).trans ((φ K e i).commutes c).symm
  change D K e i (Image.pull (point e)
    (X k.succ - C c * X (0 : Fin 3))) =
    D K e i (F₀ K e) * φ K e i (X k - C c)
  simp only [map_sub,map_mul,Image.pull_X,hC]
  rw [Image.pull_X (point e) k.succ]
  change D K e i (markedSexticForm K e k.succ) - φ K e i (C c) * D K e i (F₀ K e) = _
  rw [actual_original_marked_pair_front_coordinate K e i k]
  change D K e i (F₀ K e) * φ K e i (X k) -
    φ K e i (C c) * D K e i (F₀ K e) =
      D K e i (F₀ K e) * (φ K e i (X k) - φ K e i (C c))
  ring

private theorem mark_le_pair (i : Fin 2) (j : Ten) :
    markImage K e i j ≤ pairImage K e i j := by
  rw [markImage,Ideal.map_le_iff_le_comap,ProjectiveMarks.generators_eq,ProjectiveMarks.generators]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨k,rfl⟩
  change φ K e i (ProjectiveMarks.delta (specialList e j) k) ∈ pairImage K e i j
  obtain ⟨r,hr⟩ := NormalBase.quotient_exists e j k
  have hRead := originRead K e i j k
  rw [hr,map_mul] at hRead
  have hz : D K e i (actualOriginalMarkedPairForm K e j) * D K e i r ∈ pairImage K e i j :=
    (pairImage K e i j).mul_mem_right _ (Ideal.mem_span_singleton_self _)
  exact ((pairImage K e i j).unit_mul_mem_iff_mem (frontUnit K e i)).mp (hRead ▸ hz)

private theorem specialSeparate : Separated (specialList e) := by
  let : CharZero K := charZero_of_injective_ringHom e.injective
  intro i j hij
  have hn : specialList e i ≠ specialList e j := by
    intro h
    exact hij (sites_injective e (Prod.ext (congrFun h 0) (congrFun h 1)))
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
  exact ⟨b,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.symm)⟩

private theorem mark_product :
    (∏ j : Ten, ProjectiveMarks.pointIdeal (specialList e j)) =
      RingHom.ker (ProjectiveMarks.readings (specialList e)) := by
  rw [ProjectiveMarks.simultaneous,Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [← ProjectiveMarks.generators_eq]
  · intro j _ k _ h
    exact ProjectiveMarks.coprime (specialSeparate K e h)

theorem actual_original_marked_pair_product :
    (∏ j : Ten, actualOriginalMarkedPairForm K e j) =
      Image.conductor (point e) := by
  let E : Ten ≃ Image.Node := Equiv.ofBijective ordered reordered
  rw [Image.conductor,Fintype.prod_prod_type]
  apply Fintype.prod_equiv E
  intro j
  rw [Fintype.prod_bool]
  exact mul_comm _ _

private theorem mark_pair_product (Q : NormalBase.Quartics (point e)) (i : Fin 2) :
    (∏ j : Ten, markImage K e i j) = ∏ j : Ten, pairImage K e i j := by
  let f := Ideal.mapHom (φ K e i).toRingHom
  change (∏ j : Ten, f (ProjectiveMarks.pointIdeal (specialList e j))) =
    ∏ j : Ten, Ideal.span ({D K e i (actualOriginalMarkedPairForm K e j)} : Set (S K e i))
  rw [← map_prod f,mark_product K e,Ideal.prod_span_singleton,← map_prod (D K e i),
    actual_original_marked_pair_product K e]
  exact actual_original_first_front_overlap_conductor_ideal K e Q i

private theorem image_coprime (i : Fin 2) {j k : Ten} (h : j ≠ k) :
    markImage K e i j ⊔ markImage K e i k = ⊤ := by
  rw [markImage,markImage,← Ideal.map_sup,
    (ProjectiveMarks.coprime (specialSeparate K e h)).sup_eq,Ideal.map_top]

/-- The native extension of this individual original marked ideal is
exactly the principal ideal of its two ordered normalization branches. -/
theorem actual_original_marked_pair_front_overlap_ideal
    (Q : NormalBase.Quartics (point e)) (i : Fin 2) (j : Ten) :
    Ideal.map (originalFrontConductorOverlapPlaneMap K e i).toRingHom
      (ProjectiveMarks.pointIdeal (specialList e j)) =
    Ideal.span ({(originalFrontConductorOverlapDehom K e i (actualOriginalMarkedPairForm K e j))} : Set (OriginalFrontConductorOverlap K e i)) := by
  let I := markImage K e i
  let H := pairImage K e i
  let s := (Finset.univ : Finset Ten).erase j
  change I j = H j
  refine le_antisymm (mark_le_pair K e i j) ?_
  have hC : I j ⊔ ∏ k ∈ s, I k = ⊤ :=
    Ideal.sup_prod_eq_top (fun k hk => image_coprime K e i (Finset.mem_erase.mp hk).1.symm)
  have hRest : (∏ k ∈ s, I k) ≤ ∏ k ∈ s, H k := by
    have h : ∀ t : Finset Ten, (∏ k ∈ t, I k) ≤ ∏ k ∈ t, H k := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert k t hk ih =>
        rw [Finset.prod_insert hk,Finset.prod_insert hk]
        exact Ideal.mul_mono (mark_le_pair K e i k) ih
    exact h s
  have hT : H j * (∏ k ∈ s, I k) ≤ I j := by
    calc
      H j * (∏ k ∈ s, I k) ≤ H j * (∏ k ∈ s, H k) := Ideal.mul_mono_right hRest
      _ = ∏ k : Ten, H k := Finset.mul_prod_erase Finset.univ H (Finset.mem_univ j)
      _ = ∏ k : Ten, I k := (mark_pair_product K e Q i).symm
      _ = I j * (∏ k ∈ s, I k) := (Finset.mul_prod_erase Finset.univ I (Finset.mem_univ j)).symm
      _ ≤ I j := Ideal.mul_le_left
  calc
    H j = H j * (I j ⊔ ∏ k ∈ s, I k) := by rw [hC,← Ideal.one_eq_top,mul_one]
    _ = H j * I j ⊔ H j * (∏ k ∈ s, I k) := Ideal.mul_sup _ _ _
    _ ≤ I j := sup_le Ideal.mul_le_right hT

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
