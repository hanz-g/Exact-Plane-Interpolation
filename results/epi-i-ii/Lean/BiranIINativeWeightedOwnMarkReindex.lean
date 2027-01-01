import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Restrict the original finite Σ-labelled weighted product to the
actual own-label roster. The selected finite set is the literal
preimage under Sigma.mk i; no new enumeration or dropped positive
weights. Foreign labels contribute the unit ideal. -/
namespace BiranII.NativeWeightedOwnMarkReindex
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w

theorem actual_native_weighted_own_roster
    {X Y : Scheme.{u}} (e : Y ⟶ X) {ι : Type v} {Marks : ι → Type w}
    (i : ι) [Fintype (Marks i)] [DecidableEq (Σ j, Marks j)]
    (Q : (Σ j, Marks j) → X.IdealSheafData) (L : Marks i → Y.IdealSheafData)
    (hOwn : ∀ a, (Q ⟨i,a⟩).comap e = L a)
    (hForeign : ∀ a, a.1 ≠ i → (Q a).comap e = ⊤)
    (s : Finset (Σ j, Marks j)) (weight : (Σ j, Marks j) → ℕ) :
    let F : Finset (Marks i) := Finset.univ.filter (fun a => (⟨i,a⟩ : Σ j, Marks j) ∈ s)
    ((∏ a ∈ s, (Q a)^weight a).comap e) = ∏ a ∈ F, (L a)^weight ⟨i,a⟩ := by
  classical
  intro F
  let emb : Marks i ↪ (Σ j, Marks j) :=
    ⟨fun a => ⟨i,a⟩,fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let t : Finset (Σ j, Marks j) := s.filter (fun a => a.1 = i)
  have hemb : F.map emb = t := by
    ext a
    rcases a with ⟨j,a⟩
    constructor
    · intro ha
      obtain ⟨b,hb,he⟩ := Finset.mem_map.mp ha
      have hj : i = j := congrArg Sigma.fst he
      subst j
      have hb' : (⟨i,b⟩ : Σ j, Marks j) ∈ s := (Finset.mem_filter.mp hb).2
      exact Finset.mem_filter.mpr ⟨he ▸ hb',rfl⟩
    · intro ha
      obtain ⟨hs,hj⟩ := Finset.mem_filter.mp ha
      change j = i at hj
      subst j
      exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
  rw [comap_prod]
  simp only [comap_pow]
  have hProd : (∏ a ∈ t, ((Q a).comap e)^weight a) =
      ∏ a ∈ s, ((Q a).comap e)^weight a := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro a ha hat
    have hn : a.1 ≠ i := fun h => hat (Finset.mem_filter.mpr ⟨ha,h⟩)
    rw [hForeign a hn]
    exact one_pow _
  rw [← hProd,← hemb,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro a _
  change ((Q ⟨i,a⟩).comap e)^weight ⟨i,a⟩ = (L a)^weight ⟨i,a⟩
  rw [hOwn a]

end
end BiranII.NativeWeightedOwnMarkReindex
