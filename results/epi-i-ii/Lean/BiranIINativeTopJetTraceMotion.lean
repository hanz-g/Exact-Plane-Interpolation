import BiranIISites

/-! Real motion of the affine marked points transports the highest
layer of their actual jet kernel by the existing binaryMotion. This
closes the algebraic map-image step needed by the native geometric
top-layer trace, rather than assuming geometric selectability. -/
namespace BiranII.NativeTopJetTraceMotion
open BiranII LinearMap
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {ι : Type v}

def topJetTrace (n : ι → ℕ) (p : ι → k × k) (d : ℕ) :
    LinearMap.ker (atSites n p (d+1)) →ₗ[k] Layer k d where
  toFun c := c.val (Fin.last d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def movedJetMarks (p : ι → k × k) (a b t : k) (ht : t ≠ 0) : ι → k × k :=
  fun i => (pointMotion a b t ht).symm (p i)

theorem actual_jet_kernel_motion [Infinite k] (n : ι → ℕ) (p : ι → k × k) (D : ℕ)
    (a b t : k) (ht : t ≠ 0) (c : Lower k D) :
    atSites n p D (moveLower D a b t ht c) = 0 ↔
      atSites n (movedJetMarks p a b t ht) D c = 0 := by
  have hDown : down D (1 : k) c = c := by
    funext i j
    change (1 : k)^i.val * c i j = c i j
    simp
  have hP : zoom (1 : k) (pointMotion a b t ht).symm ∘ p = movedJetMarks p a b t ht := by
    funext i
    change (1 : k) • ((pointMotion a b t ht).symm (p i)) = _
    exact one_smul _ _
  have h := zoom_sites n p a b t ht (u := 1) one_ne_zero c
  rw [hDown,hP] at h
  exact h

theorem actual_top_jet_kernel_motion [Infinite k] (n : ι → ℕ) (p : ι → k × k) (d : ℕ)
    (a b t : k) (ht : t ≠ 0) (c : Lower k (d+1)) :
    atSites n p (d+1) (moveLower (d+1) a b t ht c) = 0 ↔
      atSites n (movedJetMarks p a b t ht) (d+1) c = 0 :=
  actual_jet_kernel_motion n p (d+1) a b t ht c

/-- The *entire* ordered jet kernel is transported by the same actual
motion, even in the lower cutoff D=0 (negative signed degree). -/
def actual_moved_jet_kernel_equiv [Infinite k]
    (n : ι → ℕ) (p : ι → k × k) (D : ℕ) (a b t : k) (ht : t ≠ 0) :
    ker (atSites n (movedJetMarks p a b t ht) D) ≃ₗ[k] ker (atSites n p D) := by
  let E := moveLower D a b t ht
  let f := atSites n p D
  let g := atSites n (movedJetMarks p a b t ht) D
  have hE (c : Lower k D) : f (E c) = 0 ↔ g c = 0 :=
    actual_jet_kernel_motion n p D a b t ht c
  refine
    { toFun := fun c => ⟨E c.val,(mem_ker).2 ((hE c.val).2 ((mem_ker).1 c.property))⟩
      invFun := fun c => ⟨E.symm c.val,(mem_ker).2 ((hE (E.symm c.val)).1 (by
        rw [E.apply_symm_apply]
        exact mem_ker.mp c.property))⟩
      left_inv := fun c => Subtype.ext (E.symm_apply_apply c.val)
      right_inv := fun c => Subtype.ext (E.apply_symm_apply c.val)
      map_add' := fun c₁ c₂ => Subtype.ext (E.map_add c₁.val c₂.val)
      map_smul' := fun r c => Subtype.ext (E.map_smul r c.val) }

/-- Lower (β) and upper (γ) defect data are preserved by the SAME
full-roster motion. The actual scheme H¹ identification, supplied
separately, converts the latter cokernel equality into genuine γ. -/
theorem actual_moved_jet_kernel_cokernel_finrank [Infinite k] [Fintype ι]
    (n : ι → ℕ) (p : ι → k × k) (D : ℕ) (a b t : k) (ht : t ≠ 0) :
    Module.finrank k (ker (atSites n (movedJetMarks p a b t ht) D)) =
      Module.finrank k (ker (atSites n p D)) ∧
    Module.finrank k (Targets k n ⧸ range (atSites n (movedJetMarks p a b t ht) D)) =
      Module.finrank k (Targets k n ⧸ range (atSites n p D)) := by
  let f := atSites n p D
  let g := atSites n (movedJetMarks p a b t ht) D
  have hK : Module.finrank k (ker g) = Module.finrank k (ker f) :=
    (actual_moved_jet_kernel_equiv n p D a b t ht).finrank_eq
  have hF := f.finrank_range_add_finrank_ker
  have hG := g.finrank_range_add_finrank_ker
  have hRF := (range f).finrank_quotient_add_finrank
  have hRG := (range g).finrank_quotient_add_finrank
  refine ⟨hK,?_⟩
  change Module.finrank k (Targets k n ⧸ range g) =
    Module.finrank k (Targets k n ⧸ range f)
  omega

theorem actual_top_jet_trace_motion [Infinite k]
    (n : ι → ℕ) (p : ι → k × k) (d : ℕ) (a b t : k) (ht : t ≠ 0) :
    LinearMap.range (topJetTrace n (movedJetMarks p a b t ht) d) =
      (LinearMap.range (topJetTrace n p d)).map (binaryMotion (d+1) a b t ht).toLinearMap := by
  let f := atSites n p (d+1)
  let f' := atSites n (movedJetMarks p a b t ht) (d+1)
  let E := moveLower (d+1) a b t ht
  let g := binaryMotion (d+1) a b t ht
  have hTop (c : Lower k (d+1)) : (E c) (Fin.last d) = g.symm (c (Fin.last d)) := rfl
  ext z
  constructor
  · rintro ⟨c,rfl⟩
    have hz : f (E c.val) = 0 :=
      (actual_top_jet_kernel_motion n p d a b t ht c.val).mpr (LinearMap.mem_ker.mp c.property)
    let c₀ : LinearMap.ker f := ⟨E c.val,LinearMap.mem_ker.mpr hz⟩
    refine ⟨topJetTrace n p d c₀,⟨c₀,rfl⟩,?_⟩
    change g ((E c.val) (Fin.last d)) = c.val (Fin.last d)
    rw [hTop,g.apply_symm_apply]
  · rintro ⟨_,⟨c,rfl⟩,hz⟩
    have hc : f (E (E.symm c.val)) = 0 := by
      rw [E.apply_symm_apply]
      exact LinearMap.mem_ker.mp c.property
    have hc' : f' (E.symm c.val) = 0 :=
      (actual_top_jet_kernel_motion n p d a b t ht (E.symm c.val)).mp hc
    let c' : LinearMap.ker f' := ⟨E.symm c.val,LinearMap.mem_ker.mpr hc'⟩
    refine ⟨c',?_⟩
    have he : c.val (Fin.last d) = g.symm ((E.symm c.val) (Fin.last d)) := by
      have h := hTop (E.symm c.val)
      rwa [E.apply_symm_apply] at h
    change (E.symm c.val) (Fin.last d) = z
    have hEq := congrArg g he
    rw [g.apply_symm_apply] at hEq
    exact hEq.symm.trans hz

end
end BiranII.NativeTopJetTraceMotion
