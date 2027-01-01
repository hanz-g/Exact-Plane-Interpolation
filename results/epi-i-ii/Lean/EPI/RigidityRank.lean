import EPI.RigiditySpecial

/-! Two linear comparisons. A matrix obtained by specializing a common integral operator has lower rank. Any obstruction detected through a second quotient has dimension bounded by that quotient. -/
namespace EPI.Incidence.Coble.Rigidity
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {z z' : Cols → K}

section Rank
variable {η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι]

omit [Fintype η] in
theorem column_rank (D : (ι → K) →ₗ[K] (η → K)) :
    (LinearMap.toMatrix' D).rank = finrank K (LinearMap.range D) := by
  have h : (LinearMap.toMatrix' D).mulVecLin = D :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec D v
  rw [← finrank_span_range_col,← range_mulVecLin,h]

omit [Fintype ι] in
theorem single_map (ρ : A →+* B) (i : ι) :
    ρ ∘ Pi.single i 1 = Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst k
    simp
  simp [Pi.single_eq_of_ne h]

theorem rank_specializes (p : Place T K L)
    (D : (ι → K) →ₗ[K] (η → K)) (E : (ι → L) →ₗ[L] (η → L))
    (M : (ι → T) → (η → T))
    (h : ∀ z, p.special ∘ M z = D (p.special ∘ z))
    (k : ∀ z, p.generic ∘ M z = E (p.generic ∘ z)) :
    finrank K (LinearMap.range D) ≤ finrank L (LinearMap.range E) := by
  rw [← column_rank,← column_rank]
  apply Entries.rank_le (p:=p)
  intro r i
  rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
  have u := h (Pi.single i 1)
  have v := k (Pi.single i 1)
  rw [single_map] at u v
  exact ⟨_,congrFun u r,congrFun v r⟩

end Rank

theorem compare {V W Z : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module K V] [Module K W] [Module K Z] [Module.Finite K W]
    (D : V →ₗ[K] W) (E : V →ₗ[K] Z) (t : Function.Surjective E)
    (k : LinearMap.ker D ≤ LinearMap.ker E) : finrank K Z ≤ finrank K W := by
  let g := (LinearMap.ker D).liftQ E k
  have r : Function.Surjective (g.comp D.quotKerEquivRange.symm.toLinearMap) := by
    intro z
    obtain ⟨v,rfl⟩ := t z
    refine ⟨D.quotKerEquivRange (Submodule.Quotient.mk v),?_⟩
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    rfl
  exact (LinearMap.finrank_le_finrank_of_surjective r).trans (Submodule.finrank_le _)

end
end EPI.Incidence.Coble.Rigidity
