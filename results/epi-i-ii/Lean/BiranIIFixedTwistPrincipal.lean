import BiranIIFixedTwistArcFamily

/-! A nonempty principal open of distinct configurations. All twists
satisfy the refined gluing estimate on this very same open. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K ι V U R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [IsDomain R] [Nonempty U] [AddCommGroup V] [Module K V]
  [Fintype ι] [FiniteDimensional K V]
  (ev : U → R →ₐ[K] K) (C : V →ₗ[K] R) (T : Frame K R) (u : ι → U)
  {J : ι → Type*} [∀ i, Fintype (J i)]
  (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)
  (g : ι → ∀ j, Layer K j ≃ₗ[K] Layer K j)
  (G : ι → (K × K) ≃ₗ[K] (K × K))

theorem all_twists_open (hg : ∀ i j, represents (g i j).symm (G i))
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0) (ht : ∀ z, cotangentSpan T (ev z)) :
    let F := terms ev C T u
    let A := forms n p g
    let B := fun i => layerAt (n i) (p i)
    ∃ q, complete B q ∧ principalOn (chartEval ev) (fun y : (Σ i, J i) → U =>
      Function.Injective y ∧
      finrank K V - ∑ i, jetLength (n i) ≤ finrank K (fatAtMany ev C (allOrders n) y) ∧
      ∀ k : ι → ℕ,
        finrank K (fatAtMany ev C (allOrders n) y) + firstRank (divided F B g q) +
        finrank K (LowerTarget A k ⧸ range (lower F A k)) + finrank K (range (higher F A k)) ≤
        finrank K (multiSeam (outerTrace ev C T u k)
          (fun i => trace (n i) (p i) (g i) (k i)))) := by
  intro F A B
  let L := FractionRing (PowerSeries K)
  obtain ⟨a,ha,b⟩ := moving_open n p g G L ev C T u hg sep ht
  obtain ⟨q,hq,h⟩ := all_twists ev C T u n p g L (fun i => ht (u i))
  refine ⟨q,hq,a,ha,fun y hy => ⟨(b y hy).1,?_,fun k => ?_⟩⟩
  · rw [← length_sigma]
    exact sections_lower ev C T _ ht y
  · exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (b y hy).2 _) _) _) (h k)

end
end BiranII.FixedTwist
