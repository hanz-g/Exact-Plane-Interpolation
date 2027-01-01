import BiranIICoefficientGluing

/-! An affine point determines the subspace of rational functions
    regular in its local ring. -/
namespace BiranII
noncomputable section
variable {K L A B : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [Algebra A L] [IsScalarTower K A L]
  [CommRing B] [Algebra K B] [Algebra B L] [IsScalarTower K B L]
  (p : A →ₐ[K] K) (q : B →ₐ[K] K)

def stalkSpace (L : Type*) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] :
    Submodule K L where
  carrier := {z | stalkOrder p 0 z}
  zero_mem' := by
    have h := stalk_regular (L := L) p (zero_mem (atPoint p ^ 0))
    rw [map_zero] at h
    exact h
  add_mem' := fun hz hw => stalk_add p hz hw
  smul_mem' := by
    intro c z hz
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply K A L]
    exact stalk_mul p (stalk_regular p (n := 0) (by simp)) hz

theorem stalkSpace_mul {v w : L}
    (hv : v ∈ stalkSpace p L) (hw : w ∈ stalkSpace p L) : v*w ∈ stalkSpace p L :=
  stalk_mul p hv hw

theorem mutual_stalk (h : mutualPlace p q L) : stalkSpace p L = stalkSpace q L := by
  ext z
  exact ⟨common_order q p h.1,common_order p q h.2⟩

end
end BiranII
