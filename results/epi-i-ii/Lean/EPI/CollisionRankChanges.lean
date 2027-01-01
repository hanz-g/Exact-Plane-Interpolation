import EPI.QuartetFamily

/-! Two rank identities for any set of restricted and inserted rows of a common matrix, as in Paper II (7.6). -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

variable {I : Type*} {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

def strengthened (R : ∀ i, V →ₗ[K] W i) (S : Finset I) : Submodule K V :=
  ⨅ i : S, ker (R i.val)

theorem restriction_rank [FiniteDimensional K V] (R : ∀ i, V →ₗ[K] W i) (S : Finset I) :
    finrank K ↥(⨆ i : S, range (R i.val).dualMap) =
      finrank K V - finrank K (strengthened R S) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (strengthened R S)
  unfold strengthened at h ⊢
  rw [Subspace.dualAnnihilator_iInf_eq] at h
  have e : (⨆ i : S, range (R i.val).dualMap) = ⨆ i : S, (ker (R i.val)).dualAnnihilator :=
    iSup_congr (fun i => (R i.val).range_dualMap_eq_dualAnnihilator_ker)
  rw [e]
  exact Nat.eq_sub_of_add_eq (by rw [add_comm];exact h)

def insertionSpace (L : ∀ i, W i →ₗ[K] Z) (S : Finset I) : Submodule K Z :=
  ⨆ i : S, range (L i.val)

def relaxed (E : V →ₗ[K] Z) (L : ∀ i, W i →ₗ[K] Z) (S : Finset I) :=
  (insertionSpace L S).mkQ.comp E

def coker (E : V →ₗ[K] Z) := finrank K (Z ⧸ range E)

theorem relax_dimension [FiniteDimensional K Z] (E : V →ₗ[K] Z) (U : Submodule K Z) :
    finrank K (U.map (range E).mkQ) + coker (U.mkQ.comp E) = coker E := by
  have a := image_kernel (range E).mkQ U
  have b := image_kernel U.mkQ (range E)
  have c := (range E).finrank_quotient_add_finrank
  have d := U.finrank_quotient_add_finrank
  have e := (range (U.mkQ.comp E)).finrank_quotient_add_finrank
  rw [Submodule.ker_mkQ] at a b
  rw [inf_comm] at b
  rw [range_comp] at e
  unfold coker
  rw [range_comp]
  omega

theorem insertion_rank [FiniteDimensional K Z] (E : V →ₗ[K] Z)
    (L : ∀ i, W i →ₗ[K] Z) (S : Finset I) :
    finrank K ↥(⨆ i : S, range ((range E).mkQ.comp (L i.val))) =
    coker E - coker (relaxed E L S) := by
  have h := relax_dimension E (insertionSpace L S)
  unfold relaxed
  have e : (⨆ i : S, range ((range E).mkQ.comp (L i.val))) =
      (insertionSpace L S).map (range E).mkQ := by
    rw [insertionSpace,Submodule.map_iSup]
    exact iSup_congr (fun i => LinearMap.range_comp _ _)
  rw [e]
  exact Nat.eq_sub_of_add_eq h

end
end EPI.Collision
