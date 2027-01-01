import BiranIIBubbleDifference
import EPI.CriticalTests

/-!
Two maps, with values on representatives, for the existing affine and
infinity charts. The relevant spaces are exactly BiranII.bubbleGlobal
and BiranII.bubbleFirst. No comparison with derived functor cohomology
or with an unspecified smooth projective surface is assumed here.
-/
namespace EPI.Bubble
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] [CharZero K] (L : Type*) [Field L]
  [Algebra K L] [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L]
  [IsFractionRing (planeRing K) L] (n : ι → ℕ) (q : ι → K × K) (D : ℕ)

local instance infiniteField : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective

omit [IsFractionRing (planeRing K) L] in
def liftSection : Lower K (D+1) →ₗ[K] L :=
  (toPlaneField K L).comp (affineLift K (D+1))

theorem lift_image :
    (ker (atSites n q (D+1))).map (liftSection L D) = bubbleGlobal L n q D := by
  rw [liftSection,Submodule.map_comp,plane_cech_zero]
  ext y
  constructor
  · rintro ⟨f,⟨hf,hg⟩,rfl⟩
    exact ⟨(regular_affine L n q f).mpr hf,⟨f,hg,rfl⟩⟩
  · rintro ⟨hf,g,hg,rfl⟩
    exact ⟨g,⟨(regular_affine L n q g).mp hf,hg⟩,rfl⟩

theorem lift_injective : Function.Injective (liftSection (K := K) L D) := by
  have h : Function.Injective (affineLift K (D+1)) :=
    fun _ _ e => values_injective K _ (congrArg Subtype.val e)
  exact to_field_injective.comp h

/-- The actual polynomial in the jet kernel maps to the same polynomial
as a rational function regular on the specified charts. -/
def globalEquiv : ker (atSites n q (D+1)) ≃ₗ[K] bubbleGlobal L n q D :=
  (Submodule.equivMapOfInjective _ (lift_injective L D) _).trans
    (LinearEquiv.ofEq _ _ (lift_image L n q D))

theorem globalEquiv_apply (x : ker (atSites n q (D+1))) :
    (globalEquiv L n q D x).val = toPlaneField K L (polynomialLift x.val) := rfl

theorem section_iff (x : Lower K (D+1)) :
    toPlaneField K L (polynomialLift x) ∈ bubbleGlobal L n q D ↔
      atSites n q (D+1) x = 0 := by
  rw [← lift_image]
  constructor
  · rintro ⟨y,hy,he⟩
    have e : y = x := lift_injective L D he
    exact e ▸ mem_ker.mp hy
  · intro h
    exact ⟨x,mem_ker.mpr h,rfl⟩

def obstruction : affineFunctions K →ₗ[K] bubbleCokernel n q D :=
  (range (atSites n q (D+1))).mkQ.comp (affineJets n q)

theorem obstruction_kernel : ker (obstruction n q D) = bubbleDifference L n q D := by
  rw [bubble_difference,obstruction,affineFat,ker_comp,Submodule.ker_mkQ,
    ← image_infinity,Submodule.comap_map_eq,sup_comm]

variable [Fintype ι]

theorem obstruction_onto (hq : Function.Injective q) :
    Function.Surjective (obstruction n q D) :=
  (range (atSites n q (D+1))).mkQ_surjective.comp (affine_jets_onto n q hq)

def firstEquiv (hq : Function.Injective q) :
    bubbleFirst L n q D ≃ₗ[K] bubbleCokernel n q D :=
  (Submodule.quotEquivOfEq _ _ (obstruction_kernel L n q D).symm).trans
    ((obstruction n q D).quotKerEquivOfSurjective (obstruction_onto n q D hq))

theorem firstEquiv_apply (hq : Function.Injective q) (f : affineFunctions K) :
    firstEquiv L n q D hq (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (affineJets n q f) := by
  rw [firstEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem dimensions (hq : Function.Injective q) :
    finrank K (bubbleGlobal L n q D) = planeDim n q (D+1) ∧
    finrank K (bubbleFirst L n q D) + tri (D+1) =
      jetLength n + planeDim n q (D+1) := by
  refine ⟨(globalEquiv L n q D).symm.finrank_eq,?_⟩
  rw [(firstEquiv L n q D hq).finrank_eq]
  have h := (range (atSites n q (D+1))).finrank_quotient_add_finrank
  have t := (atSites n q (D+1)).finrank_range_add_finrank_ker
  rw [target_dimension] at h
  rw [lower_dimension] at t
  unfold bubbleCokernel planeDim
  omega

theorem exact_iff (hq : Function.Injective q) :
    planeExact n q (D+1) ↔
    finrank K (bubbleGlobal L n q D) = tri (D+1) - jetLength n ∧
    finrank K (bubbleFirst L n q D) = jetLength n - tri (D+1) := by
  obtain ⟨e,t⟩ := dimensions L n q D hq
  rw [e,planeExact]
  omega

end
end EPI.Bubble
