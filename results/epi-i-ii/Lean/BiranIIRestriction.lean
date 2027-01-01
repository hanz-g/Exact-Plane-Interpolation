import BiranIISeam

/-! A single rank update of Lemma 2.5, on an arbitrary existing subspace X. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] [FiniteDimensional K V]

theorem image_kernel (r : V →ₗ[K] S) (X : Submodule K V) :
    finrank K (X.map r) + finrank K (X ⊓ ker r : Submodule K V) = finrank K X := by
  have a := (r.domRestrict X).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict] at a
  rw [← (Submodule.submoduleOfEquivInf (ker r) X).finrank_eq]
  exact a

theorem pullback_dim (r : V →ₗ[K] S) (X : Submodule K V) (W : Submodule K S) :
    finrank K (X ⊓ W.comap r : Submodule K V) =
      finrank K (X.map r ⊓ W : Submodule K S) + finrank K (X ⊓ ker r : Submodule K V) := by
  have a := image_kernel r (X ⊓ W.comap r)
  rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc,
      inf_eq_right.mpr (LinearMap.ker_le_comap r)] at a
  exact a.symm

variable [FiniteDimensional K S]

def codim (W : Submodule K S) : ℕ := finrank K S - finrank K W

/-- For every position one has a lower bound; equality occurs precisely
    for the transverse position of the image of the current subspace. -/
theorem step_iff (r : V →ₗ[K] S) (X : Submodule K V) (W : Submodule K S) :
    let next := max (finrank K X - codim W) (finrank K (X ⊓ ker r : Submodule K V))
    next ≤ finrank K (X ⊓ W.comap r : Submodule K V) ∧
      (finrank K (X ⊓ W.comap r : Submodule K V) = next ↔ transverse (X.map r) W) := by
  dsimp only
  rw [pullback_dim]
  have a := image_kernel r X
  have b := Submodule.finrank_sup_add_finrank_inf_eq (X.map r) W
  have c := Submodule.finrank_le (X.map r ⊔ W : Submodule K S)
  have d := W.finrank_le
  unfold codim transverse
  omega

theorem step_signed (r : V →ₗ[K] S) (X : Submodule K V) (W : Submodule K S)
    (ht : transverse (X.map r) W) :
    (finrank K (X ⊓ W.comap r : Submodule K V) : ℤ) =
      max ((finrank K X : ℤ) - codim W) (finrank K (X ⊓ ker r : Submodule K V) : ℤ) := by
  have h := (step_iff r X W).2.mpr ht
  omega

end
end BiranII
