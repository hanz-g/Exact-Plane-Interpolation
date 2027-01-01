import BiranIIFixedTwistUniform

/-! The actual subset maximum, with three explicit deductions. This
uses neither a cohomological index nor distinctness of the trial labels. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K ι V U R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [IsDomain R] [Nonempty U] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] [FiniteDimensional K V]
  (ev : U → R →ₐ[K] K) (C : V →ₗ[K] R) (T : Frame K R)
  {J : ι → Type*} [∀ i, Fintype (J i)] (n : ∀ i, J i → ℕ)

theorem refined_gluing (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) :
    principalOn (chartEval ev) (fun y : (Σ i, J i) → U =>
      Function.Injective y ∧
      finrank K V - ∑ i, jetLength (n i) ≤ finrank K (fatAtMany ev C (allOrders n) y) ∧
      ∀ (u : ι → U) (p : ∀ i, J i → K × K) (k : ι → ℕ),
      ∃ (g : ι → ∀ j, Layer K j ≃ₗ[K] Layer K j)
        (G : ι → (K × K) ≃ₗ[K] (K × K)) (q : ι → ℕ),
        (∀ i j, represents (g i j).symm (G i)) ∧
        let F := terms ev C T u
        let A := forms n p g
        let B := fun i => layerAt (n i) (p i)
        let d := finrank K (multiSeam (outerTrace ev C T u k)
          (fun i => trace (n i) (p i) (g i) (k i)))
        complete B q ∧ maximumAt (defectValue ev C u k n p) d ∧
        finrank K (fatAtMany ev C (allOrders n) y) + firstRank (divided F B g q) +
          finrank K (LowerTarget A k ⧸ range (lower F A k)) +
          finrank K (range (higher F A k)) ≤ d) := by
  obtain ⟨a,ha,h⟩ := uniform_open ev C T n sep ht
  refine ⟨a,ha,fun y hy => ⟨(h y hy).1,(h y hy).2.1,fun u p k => ?_⟩⟩
  obtain ⟨w,hw,hm⟩ := actual_seams ev C T u k n p ht
  choose b c t hne eq using hw
  let g := fun i j => binaryMotion (j+1) (b i) (c i) (t i) (hne i)
  let G := fun i => (pointMotion (b i) (c i) (t i) (hne i)).symm
  have hg : ∀ i j, represents (g i j).symm (G i) :=
    fun i j => represents_symm (point_motion j _ _ _ (hne i))
  obtain ⟨q,hq,bd⟩ := (h y hy).2.2 u p g G hg
  rw [funext eq] at hm
  exact ⟨g,G,q,hg,hq,hm,bd k⟩

end
end BiranII.FixedTwist
