import BiranIIOuterTrace
import BiranIITaylorFlag

/-! Literal common order flags of the multi-centre collision path.
Different centres may have different actual affine charts and Taylor
coefficient maps; only the underlying original section space V is
shared. Advancing each chosen centre once is exactly the common
zero kernel of the original trace maps at the current orders. -/
namespace BiranII.OriginalCollisionPathTrace
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [DecidableEq I] [FiniteDimensional k V]

def originalCollisionPathFlag (F : I → ∀ j, V →ₗ[k] Layer k j) (α : I → ℕ) : Submodule k V :=
  ⨅ i, orderFlag (F i) (α i)

def originalCollisionAdvance (α : I → ℕ) (J : Finset I) (i : I) : ℕ :=
  if i ∈ J then α i+1 else α i

def originalCollisionPathSubset (A : Finset I) (J : Finset A) : Finset I :=
  J.map ⟨Subtype.val,Subtype.val_injective⟩

def originalCollisionPathTrace (F : I → ∀ j, V →ₗ[k] Layer k j)
    (α : I → ℕ) (A : Finset I) (i : A) :
    originalCollisionPathFlag F α →ₗ[k] Layer k (α i.val) :=
  (F i.val (α i.val)).domRestrict (originalCollisionPathFlag F α)

omit [DecidableEq I] [FiniteDimensional k V] in
theorem mem_originalCollisionPathFlag
    (F : I → ∀ j, V →ₗ[k] Layer k j) (α : I → ℕ) (x : V) :
    x ∈ originalCollisionPathFlag F α ↔ ∀ i, x ∈ orderFlag (F i) (α i) :=
  Submodule.mem_iInf (fun i => orderFlag (F i) (α i))

omit [FiniteDimensional k V] in
theorem actual_original_collision_path_common_zeroes
    (F : I → ∀ j, V →ₗ[k] Layer k j) (α : I → ℕ) (A : Finset I) (J : Finset A) :
    (zerosOn (originalCollisionPathTrace F α A) J).map (originalCollisionPathFlag F α).subtype =
      originalCollisionPathFlag F (originalCollisionAdvance α (originalCollisionPathSubset A J)) := by
  classical
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply (mem_originalCollisionPathFlag _ _ _).mpr
    intro i
    have hOld := (mem_originalCollisionPathFlag _ _ _).mp w.property i
    by_cases hi : i ∈ originalCollisionPathSubset A J
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
      have hZero := (mem_common (fun i => ker (originalCollisionPathTrace F α A i)) J w).mp hw a ha
      rw [originalCollisionAdvance,ite_eq_left hi,orderFlag,Submodule.mem_inf,mem_ker]
      exact ⟨hOld,mem_ker.mp hZero⟩
    · rw [originalCollisionAdvance,ite_eq_right hi]
      change w.val ∈ orderFlag (F i) (α i)
      exact hOld
  · intro hx
    have hOld : x ∈ originalCollisionPathFlag F α := by
      apply (mem_originalCollisionPathFlag _ _ _).mpr
      intro i
      have h := (mem_originalCollisionPathFlag _ _ _).mp hx i
      by_cases hi : i ∈ originalCollisionPathSubset A J
      · rw [originalCollisionAdvance,ite_eq_left hi,orderFlag,Submodule.mem_inf] at h
        exact h.1
      · simpa only [originalCollisionAdvance,ite_eq_right hi] using h
    refine ⟨⟨x,hOld⟩,?_,rfl⟩
    apply (mem_common (fun i => ker (originalCollisionPathTrace F α A i)) J ⟨x,hOld⟩).mpr
    intro a ha
    apply mem_ker.mpr
    have hi : a.val ∈ originalCollisionPathSubset A J := Finset.mem_map.mpr ⟨a,ha,rfl⟩
    have h := (mem_originalCollisionPathFlag _ _ _).mp hx a.val
    rw [originalCollisionAdvance,ite_eq_left hi,orderFlag,Submodule.mem_inf,mem_ker] at h
    exact h.2

omit [FiniteDimensional k V] in
theorem actual_original_collision_path_trace_dimensions
    (F : I → ∀ j, V →ₗ[k] Layer k j) (α : I → ℕ) (A : Finset I) (J : Finset A) :
    outerCount (originalCollisionPathTrace F α A) J =
      (finrank k (originalCollisionPathFlag F
        (originalCollisionAdvance α (originalCollisionPathSubset A J))) : ℤ) := by
  rw [outerCount,← actual_original_collision_path_common_zeroes F α A J,
    Submodule.finrank_map_subtype_eq]

end
end BiranII.OriginalCollisionPathTrace
