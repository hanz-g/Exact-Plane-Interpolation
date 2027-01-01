import EPI.PolarMinor

/-! Test an independent family on either side by scalar coordinates.
The resulting square minor gives a rank bound in the original spaces. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

open Filter
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [Fintype J] in
theorem test_vectors {v : J → W} (h : LinearIndependent K v) :
    ∃ c : J → Dual K W, ∀ i j, c i (v j) = if i = j then 1 else 0 := by
  let S := Submodule.span K (Set.range v)
  obtain ⟨l,e⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let b := Basis.span h
  refine ⟨fun i => (b.coord i).comp l,fun i j => ?_⟩
  have eq : l (v j) = b j := by
    have k := LinearMap.congr_fun e (b j)
    simpa [b,S,Basis.span_apply] using k
  rw [LinearMap.comp_apply,eq,b.coord_apply,b.repr_self_apply]
  simp [eq_comm]

omit [Fintype J] in
theorem test_forms [FiniteDimensional K V] {f : J → Dual K V} (h : LinearIndependent K f) :
    ∃ x : J → V, ∀ i j, f i (x j) = if i = j then 1 else 0 := by
  obtain ⟨b,e⟩ := test_vectors h
  refine ⟨fun j => (Module.evalEquiv K V).symm (b j),fun i j => ?_⟩
  rw [apply_evalEquiv_symm_apply,e]
  simp [eq_comm]

def sample (c : J → Dual K W) (x : J → V) (M : V →ₗ[K] W) : Matrix J J K :=
  Matrix.of fun i j => c i (M (x j))

theorem sample_rank [FiniteDimensional K V] {c : J → Dual K W} {x : J → V} {M : V →ₗ[K] W}
    (h : (sample c x M).det ≠ 0) : Fintype.card J ≤ finrank K (range M) := by
  let y : J → range M := fun j => ⟨M (x j),mem_range_self _ _⟩
  let a : range M →ₗ[K] (J → K) := (LinearMap.pi c).comp (range M).subtype
  have t : LinearIndependent K y :=
    LinearIndependent.of_comp a (show LinearIndependent K (sample c x M).col from
      Matrix.linearIndependent_cols_of_det_ne_zero h)
  exact t.fintype_card_le_finrank

end
end EPI.Polar
