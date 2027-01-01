import BiranIIFixedTwistPrincipal
import BiranIIAttained

/-! One nonempty principal open for all choices of auxiliary centres,
plane configurations, gluing maps and twists. Only the original section
space and the list of orders determine the open. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K ι V U R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [IsDomain R] [Nonempty U] [AddCommGroup V] [Module K V]
  [Fintype ι] [FiniteDimensional K V]
  (ev : U → R →ₐ[K] K) (C : V →ₗ[K] R) (T : Frame K R)

def minimal (n : ι → ℕ) (y : ι → U) : Prop :=
  ∀ x, finrank K (fatAtMany ev C n y) ≤ finrank K (fatAtMany ev C n x)

theorem minimum_open (n : ι → ℕ) (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) :
    principalOn (chartEval ev) (fun y : ι → U => Function.Injective y ∧
      finrank K V - jetLength n ≤ finrank K (fatAtMany ev C n y) ∧ minimal ev C n y) := by
  classical
  let f := fun x => finrank K (fatAtMany ev C n x)
  have ex : ∃ d, ∃ x, f x = d := ⟨_,fun _ => Classical.arbitrary U,rfl⟩
  obtain ⟨x,hx⟩ := Nat.find_spec ex
  obtain ⟨a,ha,h⟩ := witness_distinct ev C T n sep ht x
  refine ⟨a,ha,fun y hy => ⟨(h y hy).1,sections_lower ev C T n ht y,fun z => ?_⟩⟩
  exact le_trans (h y hy).2 (hx.le.trans (Nat.find_min' ex ⟨z,rfl⟩))

variable {J : ι → Type*} [∀ i, Fintype (J i)] (n : ∀ i, J i → ℕ)

theorem uniform_open (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) :
    principalOn (chartEval ev) (fun y : (Σ i, J i) → U =>
      Function.Injective y ∧
      finrank K V - ∑ i, jetLength (n i) ≤ finrank K (fatAtMany ev C (allOrders n) y) ∧
      ∀ (u : ι → U) (p : ∀ i, J i → K × K)
        (g : ι → ∀ j, Layer K j ≃ₗ[K] Layer K j) (G : ι → (K × K) ≃ₗ[K] (K × K)),
        (∀ i j, represents (g i j).symm (G i)) →
        let F := terms ev C T u
        let A := forms n p g
        let B := fun i => layerAt (n i) (p i)
        ∃ q, complete B q ∧ ∀ k : ι → ℕ,
          finrank K (fatAtMany ev C (allOrders n) y) + firstRank (divided F B g q) +
          finrank K (LowerTarget A k ⧸ range (lower F A k)) + finrank K (range (higher F A k)) ≤
          finrank K (multiSeam (outerTrace ev C T u k)
            (fun i => trace (n i) (p i) (g i) (k i)))) := by
  obtain ⟨a,ha,h⟩ := minimum_open ev C T (allOrders n) sep ht
  rw [length_sigma] at h
  refine ⟨a,ha,fun y hy => ⟨(h y hy).1,(h y hy).2.1,?_⟩⟩
  intro u p g G hg F A B
  obtain ⟨q,hq,_,⟨x,hx⟩,b⟩ := all_twists_open ev C T u n p g G hg sep ht
  refine ⟨q,hq,fun k => ?_⟩
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right ((h y hy).2.2 x) _) _) _) ((b x hx).2.2 k)

end
end BiranII.FixedTwist
