import BiranIICechPrimitive

/-! Mixed members W(i,t)=Γ(Uᵢ∩Vₜ) record the sheaf axiom and
    restrictions to a refinement. The fine members assigned to i
    need not cover Uᵢ on their own. -/
namespace BiranII
noncomputable section
variable {K L ρ τ : Type*} [Field K] [Field L] [Algebra K L]
  (U : ρ → Submodule K L) (D : ρ → ρ → Submodule K L)
  (R : τ → CoefficientChart K L) (S : τ → Set (Submodule K L))
  (σ : τ → ρ) (W : ρ → τ → Submodule K L)

structure restrictionCover : Prop where
  glued : ∀ i, (⨅ t, W i t) ≤ U i
  single : ∀ i t, localSection R t ≤ W i t
  cross : ∀ i t, D (σ t) i ≤ W i t
  pair : ∀ t u, D (σ t) (σ u) ≤ pairSection R S t u

theorem refine_difference [Nonempty τ] (e : restrictionCover U D R S σ W)
    (h : Subsingleton (cechHOne R S)) (z : ρ → L)
    (hz : ∀ i j, z j - z i ∈ D i j) : ∃ a : L, ∀ i, z i - a ∈ U i := by
  obtain ⟨a,ha⟩ := regular_difference R S h (z ∘ σ) (fun i j => e.pair i j (hz _ _))
  refine ⟨a,fun i => e.glued i ((Submodule.mem_iInf (W i)).mpr fun t => ?_)⟩
  have r : z i - a = (z i - z (σ t)) + (z (σ t) - a) := by ring
  rw [r]
  exact add_mem (e.cross i t (hz _ _)) (e.single i t (ha t))

theorem refine_cocycle [Nonempty ρ] [Nonempty τ] (e : restrictionCover U D R S σ W)
    (h : Subsingleton (cechHOne R S)) (z : ρ → ρ → L)
    (hz : ∀ i j, z i j ∈ D i j) (hc : ∀ i j k, z j k - z i k + z i j = 0) :
    ∃ w : ρ → L, (∀ i, w i ∈ U i) ∧ ∀ i j, w j - w i = z i j := by
  obtain ⟨b⟩ := ‹Nonempty ρ›
  have hz' (i j : ρ) : z b j - z b i = z i j := by
    have g : z i j - z b j + z b i = 0 := hc b i j
    exact sub_eq_iff_eq_add.mpr (by
      have r : z i j + z b i = z b j := by
        apply sub_eq_zero.mp
        rw [add_sub_right_comm]
        exact g
      exact r.symm)
  obtain ⟨a,ha⟩ := refine_difference U D R S σ W e h (z b) (fun i j => by rw [hz'];exact hz i j)
  exact ⟨fun i => z b i - a,ha,fun i j => by rw [← hz' i j];ring⟩

end
end BiranII
