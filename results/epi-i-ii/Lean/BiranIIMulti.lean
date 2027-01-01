import BiranIICorners
import BiranIIAdjacent
import Mathlib.LinearAlgebra.Pi

/-! Matching of any finite family of dependent targets and source spaces (3.1). -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {ι : Type*} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {S B : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]

def multiSeam (r : ∀ i, V →ₗ[K] S i) (s : ∀ i, B i →ₗ[K] S i) :
    Submodule K (V × (∀ i, B i)) := seam (LinearMap.pi r) (piMap s)

theorem mem_multiSeam (r : ∀ i, V →ₗ[K] S i) (s : ∀ i, B i →ₗ[K] S i)
    (v : V) (w : ∀ i, B i) :
    (v,w) ∈ multiSeam r s ↔ ∀ i, r i v = s i (w i) := by
  unfold multiSeam
  rw [mem_seam]
  exact funext_iff

def innerKernels (s : ∀ i, B i →ₗ[K] S i) :
    ker (piMap s) ≃ₗ[K] (∀ i, ker (s i)) where
  toFun x i := ⟨x.val i, mem_ker.mpr (congrFun (mem_ker.mp x.property) i)⟩
  invFun x := ⟨fun i => (x i).val, mem_ker.mpr (funext fun i => mem_ker.mp (x i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι]

theorem accepted_as_comap (r : ∀ i, V →ₗ[K] S i) (s : ∀ i, B i →ₗ[K] S i) :
    accepted r (fun i => range (s i)) Finset.univ =
      (range (piMap s)).comap (LinearMap.pi r) := by
  ext x
  simp only [accepted, mem_common, Submodule.mem_comap, mem_range,
    Finset.mem_univ, forall_const]
  constructor
  · intro hx
    choose y hy using hx
    exact ⟨y, funext hy⟩
  · rintro ⟨y,hy⟩ i
    exact ⟨y i, congrFun hy i⟩

variable [FiniteDimensional K V] [∀ i, FiniteDimensional K (B i)]

theorem multi_dim (r : ∀ i, V →ₗ[K] S i) (s : ∀ i, B i →ₗ[K] S i) :
    finrank K (multiSeam r s) = (∑ i, finrank K (ker (s i))) +
      finrank K (accepted r (fun i => range (s i)) Finset.univ) := by
  have h := pullback_dim (LinearMap.pi r) ⊤ (range (piMap s))
  rw [top_inf_eq, Submodule.map_top, top_inf_eq] at h
  unfold multiSeam
  rw [seam_dim, accepted_as_comap, h, (innerKernels s).finrank_eq, finrank_pi_fintype]
  omega

omit [Fintype ι] in
theorem bubble_codim [∀ i, FiniteDimensional K (S i)] (s : ∀ i, B i →ₗ[K] S i)
    (k T γ : ι → ℕ) (hs : ∀ i, finrank K (S i) = k i + 1)
    (hw : ∀ i, (finrank K (B i) : ℤ) = (tri (k i + 1) : ℤ) - T i + γ i) (i : ι) :
    (codim (range (s i)) : ℤ) =
      (T i : ℤ) - tri (k i) + finrank K (ker (s i)) - γ i := by
  have h := (s i).finrank_range_add_finrank_ker
  have a := (range (s i)).finrank_le
  have b := hs i
  have c := hw i
  have d := tri_step (k i)
  unfold codim
  omega

end
end BiranII
