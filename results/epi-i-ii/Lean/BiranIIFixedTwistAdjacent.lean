import BiranIIFixedTwistArcOpen
import BiranIIDefectOne

/-! Criticality is unnecessary for these two sufficient inequalities.
The adjacent systems need not both have their expected dimensions. -/
namespace BiranII.FixedTwist
open Module
set_option autoImplicit false
noncomputable section
variable {K ι V U R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [AddCommGroup V] [Module K V] [Fintype ι] [FiniteDimensional K V]
  (ev : U → R →ₐ[K] K) (C : V →ₗ[K] R) (T : Frame K R) (u : U)
  (n : ι → ℕ) (p : ι → K × K) (k : ℕ)

theorem weak_adjacent (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : Function.Injective p)
    (hx : finrank K (fatAt ev C u k) + tri k + bubbleExcess n p k ≤
      jetLength n + (finrank K V - jetLength n))
    (hy : finrank K (fatAt ev C u (k+1)) + planeDim n p k ≤
      finrank K V - jetLength n) :
    principalOn (chartEval ev) (fun y : ι → U => Function.Injective y ∧
      finrank K (fatAtMany ev C n y) = finrank K V - jetLength n) := by
  obtain ⟨a,ha,h⟩ := single_defect ev C T u n p k sep ht hp
  refine ⟨a,ha,fun y hya => ⟨(h y hya).1,?_⟩⟩
  have upper := (h y hya).2
  unfold leftCharge at upper
  have lowerBound := sections_lower ev C T n ht y
  omega

theorem equal_length (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : Function.Injective p)
    (he : jetLength n = tri k) (hi : planeDim n p k = 0)
    (hx : finrank K (fatAt ev C u k) ≤ finrank K V - jetLength n) :
    principalOn (chartEval ev) (fun y : ι → U => Function.Injective y ∧
      finrank K (fatAtMany ev C n y) = finrank K V - jetLength n) := by
  apply weak_adjacent ev C T u n p k sep ht hp
  · have a := previous_size n p k
    have b := symbol_step (layerAt n p) k
    unfold bubbleExcess
    omega
  · have h : fatAt ev C u (k+1) ≤ fatAt ev C u k := by
      intro v hv
      exact Ideal.pow_le_pow_right (Nat.le_succ k) hv
    have a := Submodule.finrank_mono h
    omega

end
end BiranII.FixedTwist
