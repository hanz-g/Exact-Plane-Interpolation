import EPI.PolynomialPlane
import BiranIIBubbleOpens

/-! The two parent opens, evaluated in the actual function field.
All equalities are for the specified section spaces. We keep the
comparison with sheaf cohomology separate. -/
namespace EPI.PolynomialJet
open EPIOneMarkedRees MvPolynomial BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] [CharZero K]
  (L : Type*) [Field L] [Algebra K L] [Algebra (planeRing K) L]
  [IsScalarTower K (planeRing K) L] [IsFractionRing (planeRing K) L]
  (n : ι → ℕ) (q : ι → K × K) (D : ℕ)

local instance infiniteField : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective

def fieldMap (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L] : R K →ₗ[K] L :=
  (toPlaneField K L).comp (affine K)

theorem fieldMap_injective : Function.Injective (fieldMap K L) :=
  to_field_injective.comp affine_bijective.1

omit [CharZero K] [IsFractionRing (planeRing K) L] in
theorem fieldMap_polynomial {d : ℕ} (c : Lower K d) :
    fieldMap K L (polynomial K d c) = toPlaneField K L (polynomialLift c) := by
  rw [fieldMap,comp_apply,affine_polynomial]

theorem image_global : (system n q D).map (fieldMap K L) = bubbleGlobal L n q D := by
  rw [← image_system,← Submodule.map_comp,← Bubble.lift_image L n q D]
  have he : (fieldMap K L).comp (polynomial K (D+1)) = Bubble.liftSection (K := K) L D :=
    LinearMap.ext fun c => fieldMap_polynomial L c
  rw [he]

theorem given_polynomial (f : R K) :
    fieldMap K L f ∈ bubbleGlobal L n q D ↔ f.totalDegree ≤ D ∧
      ∀ i, ∀ j : Fin 2, nativeCoeff (q i) j f ∈
        (markedIdeal (q i) ^ n i).map (nativeCoeff (q i) j) := by
  rw [← image_global,← native_system]
  exact SetLike.ext_iff.mp
    (Submodule.comap_map_eq_of_injective (fieldMap_injective (K := K) L) (system n q D)) f

def globalSections : system n q D ≃ₗ[K] bubbleGlobal L n q D :=
  (Submodule.equivMapOfInjective _ (fieldMap_injective L) _).trans
    (LinearEquiv.ofEq _ _ (image_global L n q D))

theorem globalSections_apply (f : system n q D) :
    (globalSections L n q D f).val = fieldMap K L f.val := rfl

variable [Fintype ι]

def quotientFirst (hq : Function.Injective q) :
    (LocalValues n q ⧸ range (restrict n q D)) ≃ₗ[K] bubbleFirst L n q D :=
  (obstructionEquiv n q D).trans (Bubble.firstEquiv L n q D hq).symm

theorem quotientFirst_apply (hq : Function.Injective q) (f : R K) :
    quotientFirst L n q D hq (Submodule.Quotient.mk (allClasses n q f)) =
      Submodule.Quotient.mk (affine K f) := by
  apply (Bubble.firstEquiv L n q D hq).injective
  rw [quotientFirst,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
      obstructionEquiv_mk,Bubble.firstEquiv_apply,affine_square]

section Actual
variable [Uncountable K] [IsAlgClosed K]

omit [CharZero K] in
theorem image_overlap : range (fieldMap K L) = bubbleAB L q := by
  rw [bubble_ab,fieldMap,LinearMap.range_comp,LinearMap.range_eq_top.mpr affine_bijective.2,
    Submodule.map_top]

theorem image_B : (restrictTotalDegree (Fin 2) K D).map (fieldMap K L) = bubbleB L q D := by
  rw [bubble_b,fieldMap,Submodule.map_comp,infinity_image]

variable [Nonempty ι]

theorem image_A (hq : Function.Injective q) :
    ((intersection n q).restrictScalars K).map (fieldMap K L) = bubbleA L n q := by
  rw [bubbleA,bubble_charts n q hq,fieldMap,Submodule.map_comp,ideal_image,marked_extension]

theorem two_opens (hq : Function.Injective q) :
    (system n q D).map (fieldMap K L) = bubbleA L n q ⊓ bubbleB L q D := by
  rw [physical_global L n q D hq,image_global]

/-- Every simultaneous rational section in the two specified opens has
a unique degree-bounded polynomial representative, with the two native
chart powers at every original label. -/
theorem descent_two_opens (hq : Function.Injective q) (z : L) :
    z ∈ bubbleA L n q ⊓ bubbleB L q D ↔
    ∃! f : R K, fieldMap K L f = z ∧ f.totalDegree ≤ D ∧
      ∀ i, ∀ j : Fin 2, nativeCoeff (q i) j f ∈
        (markedIdeal (q i) ^ n i).map (nativeCoeff (q i) j) := by
  rw [← two_opens L n q D hq]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,⟨rfl,(native_system n q D f).mp hf⟩,fun _ h => fieldMap_injective L h.1⟩
  · rintro ⟨f,hf,_⟩
    exact ⟨f,(native_system n q D f).mpr hf.2,hf.1⟩

theorem overlap_image (hq : Function.Injective q) :
    (((intersection n q).restrictScalars K) ⊔ restrictTotalDegree (Fin 2) K D).map
      (fieldMap K L) = bubbleA L n q ⊔ bubbleB L q D := by
  rw [Submodule.map_sup,image_A L n q hq,image_B L q D]

def differences : Submodule K (bubbleAB L q) :=
  (bubbleA L n q ⊔ bubbleB L q D).comap (bubbleAB L q).subtype

def onOverlap : R K →ₗ[K] bubbleAB L q :=
  (fieldMap K L).codRestrict _ fun f => by rw [← image_overlap];exact ⟨f,rfl⟩

omit [Nonempty ι] in
theorem onOverlap_bijective : Function.Bijective (onOverlap L q) := by
  refine ⟨fun f g h => fieldMap_injective L (congrArg Subtype.val h),?_⟩
  intro v
  have hv : v.val ∈ range (fieldMap K L) :=
    (SetLike.ext_iff.mp (image_overlap L q) v.val).mpr v.property
  obtain ⟨f,hf⟩ := hv
  exact ⟨f,Subtype.ext hf⟩

def functionOverlap : affineFunctions K ≃ₗ[K] bubbleAB L q :=
  (LinearEquiv.ofBijective _ affine_bijective).symm.trans
    (LinearEquiv.ofBijective _ (onOverlap_bijective L q))

omit [Nonempty ι] in
theorem functionOverlap_apply (f : affineFunctions K) :
    (functionOverlap L q f).val = toPlaneField K L f := by
  obtain ⟨g,rfl⟩ := affine_bijective.2 f
  let e := LinearEquiv.ofBijective (affine K) affine_bijective
  change (onOverlap L q (e.symm (e g))).val = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem image_differences (hq : Function.Injective q) :
    (bubbleDifference L n q D).map (functionOverlap L q).toLinearMap =
      differences L n q D := by
  ext z
  obtain ⟨g,rfl⟩ := (onOverlap_bijective L q).2 z
  have h : functionOverlap L q (affine K g) = onOverlap L q g :=
    Subtype.ext (functionOverlap_apply L q _)
  have hx : (affine K g) ∈ bubbleDifference L n q D ↔
      fieldMap K L g ∈ (bubbleA L n q ⊔ bubbleB L q D : Submodule K L) := by
    rw [bubble_difference,← ideal_image n q,← infinity_image,← Submodule.map_sup,
      ← overlap_image L n q D hq]
    exact (SetLike.ext_iff.mp (Submodule.comap_map_eq_of_injective affine_bijective.1 _) g).trans
      (SetLike.ext_iff.mp (Submodule.comap_map_eq_of_injective (fieldMap_injective L) _) g).symm
  constructor
  · rintro ⟨f,hf,he⟩
    have e : f = affine K g := (functionOverlap L q).injective (he.trans h.symm)
    exact hx.mp (e ▸ hf)
  · exact fun hz => ⟨_,hx.mpr hz,h⟩

def twoOpenFirst (hq : Function.Injective q) :
    bubbleFirst L n q D ≃ₗ[K] (bubbleAB L q ⧸ differences L n q D) :=
  Submodule.Quotient.equiv _ _ (functionOverlap L q) (image_differences L n q D hq)

theorem twoOpenFirst_apply (hq : Function.Injective q) (f : affineFunctions K) :
    twoOpenFirst L n q D hq (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (functionOverlap L q f) := rfl

end Actual
end
end EPI.PolynomialJet
