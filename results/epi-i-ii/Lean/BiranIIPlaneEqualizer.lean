import BiranIIPlaneObstruction

/-! The corresponding degree-zero equalizer identifies precisely
the homogeneous system restricted to the affine chart. -/
namespace BiranII
open LinearMap Module
noncomputable section
variable {K ι : Type*} [Field K] [Infinite K]
  (n : ι → ℕ) (q : ι → K × K) (k : ℕ)

def affineLift (K : Type*) [Field K] (k : ℕ) : Lower K k →ₗ[K] affineFunctions K :=
  (polynomialValues K k).codRestrict _ (fun c => (polynomialLift c).property)

def planeCechZero := affineFat n q ⊓ atInfinity K k

theorem plane_cech_zero :
    (ker (atSites n q (k+1))).map (affineLift K (k+1)) = planeCechZero n q k := by
  ext f
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨(affine_jets_of n q c).trans hc,⟨c,rfl⟩⟩
  rintro ⟨hf,c,hc⟩
  have e : polynomialLift c = f := Subtype.ext hc
  refine ⟨c,?_,e⟩
  change atSites n q (k+1) c = 0
  rw [← affine_jets_of,e]
  exact hf

theorem plane_sections :
    finrank K (planeCechZero n q k) = planeDim n q (k+1) := by
  have e : Function.Injective (affineLift K (k+1)) :=
    fun _ _ h => values_injective K (k+1) (congrArg Subtype.val h)
  rw [← plane_cech_zero]
  exact (Submodule.equivMapOfInjective _ e _).symm.finrank_eq

end
end BiranII
