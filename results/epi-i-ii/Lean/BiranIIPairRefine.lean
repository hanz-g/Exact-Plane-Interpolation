import BiranIIRefineDifference

/-! Injectivity in degree one for the two-open test, not
    surjectivity. Diagonal entries of the test cocycle vanish. -/
namespace BiranII
noncomputable section
variable {K L τ : Type*} [Field K] [Field L] [Algebra K L]
  (U V I : Submodule K L) (R : τ → CoefficientChart K L)
  (S : τ → Set (Submodule K L)) (σ : τ → Bool) (W : Bool → τ → Submodule K L)

def pairMembers (i : Bool) := if i then V else U
def crossMembers (i j : Bool) := if i = j then (⊥ : Submodule K L) else I

theorem pair_refine [Nonempty τ]
    (e : restrictionCover (pairMembers U V) (crossMembers I) R S σ W)
    (h : Subsingleton (cechHOne R S)) : I ≤ U ⊔ V := by
  intro z hz
  let y : Bool → L := fun i => if i then z else 0
  have hy : ∀ i j, y j - y i ∈ crossMembers I i j := by
    intro i j
    cases i <;> cases j <;> simp [y,crossMembers,hz,neg_mem hz]
  obtain ⟨a,ha⟩ := refine_difference _ _ _ _ _ _ e h y hy
  have hU : -a ∈ U := by simpa only [zero_sub] using (show 0-a ∈ U from ha false)
  have hV : z-a ∈ V := ha true
  exact Submodule.mem_sup.mpr ⟨-(-a),neg_mem hU,z-a,hV,by ring⟩
end
end BiranII
