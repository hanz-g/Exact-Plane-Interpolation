import BiranIIPlaneBoundary
import Mathlib.LinearAlgebra.Isomorphisms

/-! The Čech obstruction on the two large opens is precisely the
usual fat-point cokernel; no smoothness of the plane has to be
imported for this linear identification. -/
namespace BiranII
open LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [Infinite K]
  (n : ι → ℕ) (q : ι → K × K) (k : ℕ)

theorem plane_cech_one [Fintype ι] (hq : Function.Injective q) :
    Nonempty (planeCechOne n q k ≃ₗ[K] bubbleCokernel n q k) := by
  let r := range (atSites n q (k+1))
  let f := r.mkQ.comp (affineJets n q)
  have hf : Function.Surjective f := r.mkQ_surjective.comp (affine_jets_onto n q hq)
  have hx : ker f = affineFat n q ⊔ atInfinity K k := by
    change ker ((range (atSites n q (k+1))).mkQ.comp (affineJets n q)) = _
    rw [affineFat,ker_comp,Submodule.ker_mkQ,← image_infinity,Submodule.comap_map_eq,sup_comm]
  unfold planeCechOne
  rw [← hx]
  exact ⟨f.quotKerEquivOfSurjective hf⟩

theorem plane_acyclic_iff [Fintype ι] (hq : Function.Injective q) :
    Subsingleton (planeCechOne n q k) ↔ Subsingleton (bubbleCokernel n q k) := by
  obtain ⟨e⟩ := plane_cech_one n q k hq
  exact ⟨fun h => ⟨fun a b => e.symm.injective (h.elim _ _)⟩,
    fun h => ⟨fun a b => e.injective (h.elim _ _)⟩⟩

end
end BiranII
