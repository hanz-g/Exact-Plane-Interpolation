import BiranIIFormula

/-! Simultaneous gluing on a surface chart, with Euler lower bound
    and arbitrary defects. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] {J : ι → Type*} [Fintype ι] [DecidableEq ι]
  [FiniteDimensional K V] [∀ i, Fintype (J i)] (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (T : Frame K A) (u : ι → U) (k : ι → ℕ) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)

omit [DecidableEq ι] in
theorem length_sigma : jetLength (allOrders n) = ∑ i, jetLength (n i) := by
  simp only [jetLength,Fintype.sum_sigma,allOrders]

variable [IsDomain A] [Nonempty U]

theorem defect_chart
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : ∀ i, Function.Injective (p i))
    (χ : ℤ) (e : χ ≤ finrank K V) :
    ∃ B : ℤ, maximumAt (defectValue ev C u k n p) B ∧
      principalOn (chartEval ev) (fun y : (Σ i, J i) → U =>
        Function.Injective y ∧ max (χ - ∑ i, (jetLength (n i) : ℤ)) 0 ≤
          (finrank K (fatAtMany ev C (allOrders n) y) : ℤ) ∧
          (finrank K (fatAtMany ev C (allOrders n) y) : ℤ) ≤ B) := by
  obtain ⟨I,_,hi⟩ := Finset.exists_max_image Finset.univ (defectValue ev C u k n p)
    Finset.univ_nonempty
  have hb := fun S => hi S (Finset.mem_univ _)
  obtain ⟨a,ha,h⟩ := simultaneous_open ev C n T u p k sep ht hp
    ((budget_formula ev C u k n p _).mpr hb)
  refine ⟨_,⟨hb,I,rfl⟩,a,ha,fun y hy => ⟨(h y hy).1,?_,(h y hy).2⟩⟩
  have eq := (chartJets T ev C (allOrders n) y).finrank_range_add_finrank_ker
  have le := (range (chartJets T ev C (allOrders n) y)).finrank_le
  rw [chart_ker_is_fat ev C T (fun v => cotangent_euler _ _ (ht v))] at eq
  rw [target_dimension,length_sigma] at le
  rw [← Nat.cast_sum]
  omega

end
end BiranII
