import BiranIINativeTopJetTraceMotion

/-! The scalar in the original projective two-coordinate change is
harmless for the actual marked-jet kernel/cokernel and its top-layer
trace image. This extends the already strict u=1 point motion to
the actual arbitrary nonzero scalar zoom used by the PGL₂ big cell. -/
namespace BiranII.NativeActualZoomedJetMotion
open BiranII BiranII.NativeTopJetTraceMotion Module LinearMap
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {ι : Type v}

def actualDownEquiv (D : ℕ) (u : k) (hu : u ≠ 0) : Lower k D ≃ₗ[k] Lower k D where
  toLinearMap := down D u
  invFun := down D u⁻¹
  left_inv c := by
    funext i
    change u⁻¹^i.val • (u^i.val • c i) = c i
    rw [← mul_smul,← mul_pow,inv_mul_cancel₀ hu,one_pow,one_smul]
  right_inv c := by
    funext i
    change u^i.val • (u⁻¹^i.val • c i) = c i
    rw [← mul_smul,← mul_pow,mul_inv_cancel₀ hu,one_pow,one_smul]

def actualZoomedJetEquiv (D : ℕ) (a b t : k) (ht : t ≠ 0) (u : k) (hu : u ≠ 0) :
    Lower k D ≃ₗ[k] Lower k D :=
  (actualDownEquiv D u hu).trans (moveLower D a b t ht)

def zoomedMarks (p : ι → k × k) (a b t : k) (ht : t ≠ 0) (u : k) : ι → k × k :=
  zoom u (pointMotion a b t ht).symm ∘ p

theorem actual_zoomed_jet_kernel_motion [Infinite k] (n : ι → ℕ) (p : ι → k × k)
    (D : ℕ) (a b t : k) (ht : t ≠ 0) (u : k) (hu : u ≠ 0) (c : Lower k D) :
    atSites n p D (actualZoomedJetEquiv D a b t ht u hu c) = 0 ↔
      atSites n (zoomedMarks p a b t ht u) D c = 0 :=
  zoom_sites n p a b t ht hu c

def actual_zoomed_jet_kernel_equiv [Infinite k]
    (n : ι → ℕ) (p : ι → k × k) (D : ℕ) (a b t : k) (ht : t ≠ 0)
    (u : k) (hu : u ≠ 0) :
    ker (atSites n (zoomedMarks p a b t ht u) D) ≃ₗ[k] ker (atSites n p D) := by
  let E := actualZoomedJetEquiv D a b t ht u hu
  let f := atSites n p D
  let g := atSites n (zoomedMarks p a b t ht u) D
  have hE (c : Lower k D) : f (E c) = 0 ↔ g c = 0 :=
    actual_zoomed_jet_kernel_motion n p D a b t ht u hu c
  refine
    { toFun := fun c => ⟨E c.val,(mem_ker).2 ((hE c.val).2 ((mem_ker).1 c.property))⟩
      invFun := fun c => ⟨E.symm c.val,(mem_ker).2 ((hE (E.symm c.val)).1 (by
        rw [E.apply_symm_apply]
        exact mem_ker.mp c.property))⟩
      left_inv := fun c => Subtype.ext (E.symm_apply_apply c.val)
      right_inv := fun c => Subtype.ext (E.apply_symm_apply c.val)
      map_add' := fun c₁ c₂ => Subtype.ext (E.map_add c₁.val c₂.val)
      map_smul' := fun r c => Subtype.ext (E.map_smul r c.val) }

theorem actual_zoomed_jet_kernel_cokernel_finrank [Infinite k] [Fintype ι]
    (n : ι → ℕ) (p : ι → k × k) (D : ℕ) (a b t : k) (ht : t ≠ 0)
    (u : k) (hu : u ≠ 0) :
    Module.finrank k (ker (atSites n (zoomedMarks p a b t ht u) D)) =
      Module.finrank k (ker (atSites n p D)) ∧
    Module.finrank k (Targets k n ⧸ range (atSites n (zoomedMarks p a b t ht u) D)) =
      Module.finrank k (Targets k n ⧸ range (atSites n p D)) := by
  let f := atSites n p D
  let g := atSites n (zoomedMarks p a b t ht u) D
  have hK : Module.finrank k (ker g) = Module.finrank k (ker f) :=
    (actual_zoomed_jet_kernel_equiv n p D a b t ht u hu).finrank_eq
  have hF := f.finrank_range_add_finrank_ker
  have hG := g.finrank_range_add_finrank_ker
  have hRF := (range f).finrank_quotient_add_finrank
  have hRG := (range g).finrank_quotient_add_finrank
  refine ⟨hK,?_⟩
  change Module.finrank k (Targets k n ⧸ range g) =
    Module.finrank k (Targets k n ⧸ range f)
  omega

theorem actual_zoomed_top_jet_trace_motion [Infinite k]
    (n : ι → ℕ) (p : ι → k × k) (d : ℕ) (a b t : k) (ht : t ≠ 0)
    (u : k) (hu : u ≠ 0) :
    range (topJetTrace n (zoomedMarks p a b t ht u) d) =
      (range (topJetTrace n p d)).map (binaryMotion (d+1) a b t ht).toLinearMap := by
  let f := atSites n p (d+1)
  let f' := atSites n (zoomedMarks p a b t ht u) (d+1)
  let E := actualZoomedJetEquiv (d+1) a b t ht u hu
  let g := binaryMotion (d+1) a b t ht
  let W := (range (topJetTrace n p d)).map g.toLinearMap
  have hTop (c : Lower k (d+1)) :
      (E c) (Fin.last d) = u^d • g.symm (c (Fin.last d)) := by
    change g.symm (u^d • c (Fin.last d)) = _
    exact g.symm.map_smul _ _
  ext z
  constructor
  · rintro ⟨c,rfl⟩
    have hz : f (E c.val) = 0 :=
      (actual_zoomed_jet_kernel_motion n p (d+1) a b t ht u hu c.val).mpr
        (mem_ker.mp c.property)
    let c₀ : ker f := ⟨E c.val,mem_ker.mpr hz⟩
    have hmem : u^d • c.val (Fin.last d) ∈ W := by
      refine ⟨topJetTrace n p d c₀,⟨c₀,rfl⟩,?_⟩
      change g ((E c.val) (Fin.last d)) = _
      rw [hTop,g.map_smul,g.apply_symm_apply]
    have h := W.smul_mem (u^d)⁻¹ hmem
    rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hu),one_smul] at h
    exact h
  · rintro ⟨_,⟨c,rfl⟩,hz⟩
    have hc : f (E (E.symm c.val)) = 0 := by
      rw [E.apply_symm_apply]
      exact mem_ker.mp c.property
    have hc' : f' (E.symm c.val) = 0 :=
      (actual_zoomed_jet_kernel_motion n p (d+1) a b t ht u hu (E.symm c.val)).mp hc
    let c' : ker f' := ⟨E.symm c.val,mem_ker.mpr hc'⟩
    have he := hTop (E.symm c.val)
    rw [E.apply_symm_apply] at he
    change g (c.val (Fin.last d)) = z at hz
    have hz' : z = u^d • (E.symm c.val) (Fin.last d) := by
      rw [← hz,he,g.map_smul,g.apply_symm_apply]
    rw [hz']
    exact (range (topJetTrace n (zoomedMarks p a b t ht u) d)).smul_mem _ ⟨c',rfl⟩

end
end BiranII.NativeActualZoomedJetMotion
