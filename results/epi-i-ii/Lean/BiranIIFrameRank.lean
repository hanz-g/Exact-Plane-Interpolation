import BiranIIRegularColumns

/-! Attainment on a nonempty open subset of changes of tangent frame.
    The assertion is on GL₂ itself, with the open condition pulled back
    from the ambient affine space of all four entries per frame. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K]

def frameEntries (g : ι → (K × K) ≃ₗ[K] (K × K)) (z : ι × Bool) : K × K :=
  if z.2 then g z.1 (1,0) else g z.1 (0,1)

def generalFrames (P : (ι → (K × K) ≃ₗ[K] (K × K)) → Prop) : Prop :=
  ∃ D : MvPolynomial ((ι × Bool) × Bool) K,
    (∃ g, MvPolynomial.eval (components (frameEntries g)) D ≠ 0) ∧
    ∀ g, MvPolynomial.eval (components (frameEntries g)) D ≠ 0 → P g

variable {V : Type*} [AddCommGroup V] [Module K V]
  {B : ι → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
  {d : ι → ℕ} (r : ∀ i, V →ₗ[K] Layer K (d i)) (s : ∀ i, B i →ₗ[K] Layer K (d i))

theorem frame_ker [Infinite K] (g : ι → (K × K) ≃ₗ[K] (K × K)) (i : ι) :
    ker (columnTrace s (frameEntries g) i) = ker (s i) := by
  have h : Function.Surjective (changeColumns (frameEntries g (i,false))
      (frameEntries g (i,true))) := by
    change Function.Surjective (changeColumns ((g i).toLinearMap (0,1))
      ((g i).toLinearMap (1,0)))
    rw [recover_columns]
    exact (g i).surjective
  exact ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (binary_column_injective h (d i)))

variable [Fintype ι] [FiniteDimensional K V] [∀ i, FiniteDimensional K (B i)]

theorem general_upper [Infinite K] (q : ∀ i, B i →ₗ[K] Layer K (d i))
    (hq : ∀ i, q i ∈ motionFamily s i) :
    generalFrames (fun g => finrank K (multiSeam r (columnTrace s (frameEntries g))) ≤
      finrank K (multiSeam r q)) := by
  choose a b t ht he using (fun i => show ∃ a b t : K, ∃ ht : t ≠ 0,
    q i = movedTrace (s i) a b t ht from hq i)
  let f := fun i => pointMotion (a i) (b i) (t i) (ht i)
  have h : q = columnTrace s (frameEntries f) := by
    funext i
    rw [he]
    exact congrArg (fun u => LinearMap.comp u (s i))
      (recover_binary _ _ (point_motion (d i) (a i) (b i) (t i) (ht i))).symm
  obtain ⟨D,hD,H⟩ := principal_kernel (columnMatch r s) (regular_match r s) (frameEntries f)
  refine ⟨D,⟨f,hD.symm ▸ one_ne_zero⟩,?_⟩
  intro g hg
  rw [h]
  exact H _ hg

end
end BiranII
