import BiranIIFixedTwistArcOpen
import BiranIIFixedTwistSimultaneous
import BiranIIFixedTwistMotion

/-! The simultaneous motion lives on the dependent sum of all original
labels. Flattening the targets preserves the literal generic kernel. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K ι V U R : Type*} [Field K] [AddCommGroup V] [Module K V]
  {J : ι → Type*} (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)
  (F : ι → ∀ j, V →ₗ[K] Layer K j)
  (g : ι → ∀ j, Layer K j ≃ₗ[K] Layer K j)
  (G : ι → (K × K) ≃ₗ[K] (K × K))

def moving (d : ℕ) : V →ₗ[K] Targets K (allOrders n) :=
  LinearMap.pi fun z => (proj z.2).comp (movingJet (F z.1) (n z.1) (p z.1) d)

variable [Fintype ι] [∀ i, Fintype (J i)] [FiniteDimensional K V]
  (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem flatten [Infinite K] (hg : ∀ i j, represents (g i j).symm (G i)) :
    ker (genericMap L (moving n (fun i => G i ∘ p i) F)) =
    ker (genericMap L (full F (fun i => layerAt (n i) (p i)) g)) := by
  ext x
  rw [mem_ker,mem_ker,rows_family_iff,rows_family_iff]
  have h (i : ι) : genericMap L (turnSeries (F i) (layerAt (n i) (p i)) (g i)) x = 0 ↔
      ∀ j : J i, genericMap L (fun d =>
        (proj j).comp (movingJet (F i) (n i) (G i ∘ p i) d)) x = 0 := by
    rw [← mem_ker,moved_kernel L _ _ _ _ _ (hg i),mem_ker,rows_family_iff]
  exact ⟨fun f i => (h i).mpr (fun j => f ⟨i,j⟩),fun f z => (h z.1).mp (f z.1) z.2⟩

variable [CharZero K] [CommRing R] [Algebra K R]
  (ev : U → R →ₐ[K] K) (C : V →ₗ[K] R) (T : Frame K R) (u : ι → U)

omit [FiniteDimensional K V] in
theorem moving_regular (v : V) :
    vectorArc ev (fun z : Σ i, J i => chartMove T (ev (u z.1)) (p z.1 z.2))
      (fun x => chartJets T ev C (allOrders n) x v)
      (fun d => moving n p (terms ev C T u) d v) := by
  apply regular_arc_pi
  intro z
  apply regular_arc_pi
  intro j
  apply regular_arc_pi
  intro l
  apply regular_arc_scalar
  let a := chartPartial T l.val l.rev.val (C v)
  refine ⟨MvPolynomial.X (z,a),fun x => chart_eval_x ev x z a,?_⟩
  intro r
  rw [chart_arc_x]
  exact jet_taylor T (p z.1 z.2) (ev (u z.1)) r j.val (C v) l

theorem moving_open [IsDomain R] [Nonempty U] (hg : ∀ i j, represents (g i j).symm (G i))
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0) (ht : ∀ z, cotangentSpan T (ev z)) :
    principalOn (chartEval ev) (fun y : (Σ i, J i) → U =>
      Function.Injective y ∧ finrank K (fatAtMany ev C (allOrders n) y) ≤
        finrank L (ker (genericMap L (full (terms ev C T u) (fun i => layerAt (n i) (p i)) g)))) := by
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) (Nat.cast_injective (R := K))
  rw [← flatten n p _ g G L hg]
  exact principal_arc ev C T (allOrders n) L sep ht _ _
    (moving_regular n (fun i => G i ∘ p i) ev C T u)

end
end BiranII.FixedTwist
