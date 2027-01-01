import EPICobleVeryGeneralSystemsFamily


/-! Paper I : a single actual ordered marked affine tuple realizes the universal generic plane
dimension for every multiplicity list and degree. Countably many exact rank-minor opens from the
strict generic-open provider are met together with the finite distinct-coordinate conditions.
This does not claim any universal dimension is its expected value. -/
noncomputable section
namespace EPI.CobleOneVeryGeneralMarkedConfiguration
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.CobleVeryGeneralSystems
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] [Uncountable K]
variable {ι : Type w} [Fintype ι]

theorem exists_one_distinct_marked_configuration_realizing_all_universal_planeDim :
    ∃ p : ι → K × K, Function.Injective (fun i => (p i).1) ∧
      Function.Injective p ∧ ∀ (n : ι → ℕ) (d : ℕ),
        planeDim n p d = planeDim n (universalGenericMarks K (ι := ι)) d := by
  obtain ⟨f,hf,h⟩ := marked_systems_exceptional_family K ι
  obtain ⟨p,hp,_⟩ := avoid_additional_tests f hf (fun _ : Unit => 1) (fun _ => one_ne_zero)
  exact ⟨p,h K (RingHom.id K) p hp⟩

end EPI.CobleOneVeryGeneralMarkedConfiguration
