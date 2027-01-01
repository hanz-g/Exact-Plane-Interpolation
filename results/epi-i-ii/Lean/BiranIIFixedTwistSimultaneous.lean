import BiranIIFixedTwistMatching
import BiranIIFixedTwistNormalized

/-! With the same moving points, a single cutoff and first differential
work for every vector of twists. No independence of the rows is assumed. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K ι V U R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [AddCommGroup V] [Module K V] [Fintype ι] [FiniteDimensional K V]
  (ev : U → R →ₐ[K] K) (C : V →ₗ[K] R) (T : Frame K R) (u : ι → U)
  {J : ι → Type*} [∀ i, Fintype (J i)]
  (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)
  (g : ι → ∀ j, Layer K j ≃ₗ[K] Layer K j)
  (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem all_twists (ht : ∀ i, cotangentSpan T (ev (u i))) :
    let F := terms ev C T u
    let A := forms n p g
    let B := fun i => layerAt (n i) (p i)
    ∃ q, complete B q ∧ ∀ k : ι → ℕ,
      finrank L (ker (genericMap L (full F B g))) + firstRank (divided F B g q) +
      finrank K (LowerTarget A k ⧸ range (lower F A k)) + finrank K (range (higher F A k)) ≤
      finrank K (multiSeam (outerTrace ev C T u k)
        (fun i => trace (n i) (p i) (g i) (k i))) := by
  intro F A B
  obtain ⟨q,hq⟩ := choose_cutoff B
  refine ⟨q,hq,fun k => ?_⟩
  rw [matching_loss ev C T u k n p g ht]
  exact Nat.add_le_add_right (Nat.add_le_add_right (divided_bound F B g q L hq) _) _

end
end BiranII.FixedTwist
