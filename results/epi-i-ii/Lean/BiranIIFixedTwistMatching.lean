import BiranIIFixedTwistPlane
import BiranIIOuterTrace

/-! Exact loss for the original matching tuples, with the simultaneous
outer fat-point subspace and all the actual plane jet maps. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K ι V U R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [AddCommGroup V] [Module K V]
  (ev : U → R →ₐ[K] K) (C : V →ₗ[K] R) (T : Frame K R) (u : ι → U)
  (k : ι → ℕ) {J : ι → Type*} (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)
  (g : ι → ∀ j, Layer K j ≃ₗ[K] Layer K j)

abbrev forms := fun i => movedKernel (layerAt (n i) (p i)) (g i)
abbrev terms := fun i => chartSymbol T ev C (u i)

variable [Fintype ι]
theorem accepted_outer (ht : ∀ i, cotangentSpan T (ev (u i))) :
    (accepted (outerTrace ev C T u k)
      (fun i => range (trace (n i) (p i) (g i) (k i))) Finset.univ).map
        (fatAtMany ev C k u).subtype = outer (terms ev C T u) (forms n p g) k := by
  ext x
  simp only [Submodule.mem_map,accepted,mem_common,Submodule.mem_comap,
    trace_image,Finset.mem_univ,forall_const]
  have low (i) : C x ∈ atPoint (ev (u i)) ^ k i ↔
      ∀ j < k i, terms ev C T u i j x = 0 :=
    chart_ideal_iff T (ev (u i)) (cotangent_euler _ _ (ht i)) (C x) (k i)
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    exact ⟨(low i).mp ((mem_fatAtMany _ _ _ _ _).mp y.property i),hy i⟩
  · intro h
    have a : x ∈ fatAtMany ev C k u :=
      (mem_fatAtMany _ _ _ _ _).mpr (fun i => (low i).mpr (h i).1)
    exact ⟨⟨x,a⟩,fun i => (h i).2,rfl⟩

variable [∀ i, Fintype (J i)] [FiniteDimensional K V]

theorem matching_loss (ht : ∀ i, cotangentSpan T (ev (u i))) :
    let F := terms ev C T u
    let A := forms n p g
    finrank K (multiSeam (outerTrace ev C T u k) (fun i => trace (n i) (p i) (g i) (k i))) =
      finrank K (limitSpace F A) + finrank K (LowerTarget A k ⧸ range (lower F A k)) +
        finrank K (range (higher F A k)) := by
  intro F A
  rw [multi_dim,← fixed_loss,← accepted_outer ev C T u k n p g ht,
    Submodule.finrank_map_subtype_eq]
  congr 1
  unfold LowerTarget
  rw [finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_kernel,finrank_pi_fintype]
  exact (lower_count (n i) (p i) (g i) (k i)).symm

end
end BiranII.FixedTwist
