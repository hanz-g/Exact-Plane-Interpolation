import EPI.SeamCopiesClopen

/-! The labels enumerate all irreducible components once, including after gluing. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
variable {J : Type u} {p : J → Patch n Z}
variable (h : Covers p) [IrreducibleSpace Z]

theorem copy_irreducible (i : Fin n) : IsIrreducible (Set.range (copy h i)) := by
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ Z).image _ (copy h i).continuous.continuousOn

theorem component (i : Fin n) : Set.range (copy h i) ∈ irreducibleComponents (glued h) := by
  refine ⟨copy_irreducible h i,?_⟩
  intro T ht l
  apply ht.isConnected.isPreconnected.subset_isClopen (clopen h i)
  obtain ⟨x,b⟩ := (copy_irreducible h i).nonempty
  exact ⟨x,l b,b⟩

theorem components_iff (T : Set (glued h)) :
    T ∈ irreducibleComponents (glued h) ↔ ∃ i, Set.range (copy h i) = T := by
  refine ⟨fun g => ?_,fun ⟨i,r⟩ => r ▸ component h i⟩
  obtain ⟨x,m⟩ := g.1.nonempty
  obtain ⟨i,b,_⟩ := copy_unique h x
  have u := g.1.isConnected.isPreconnected.subset_isClopen (clopen h i) ⟨x,m,b⟩
  exact ⟨i,Set.Subset.antisymm (g.2 (copy_irreducible h i) u) u⟩

def labels : Fin n ≃ ↥(irreducibleComponents (glued h)) :=
  Equiv.ofBijective (fun i => ⟨Set.range (copy h i),component h i⟩) (by
    constructor
    · intro i j l
      have e : Set.range (copy h i) = Set.range (copy h j) := congrArg Subtype.val l
      obtain ⟨x⟩ := (inferInstance : Nonempty Z)
      obtain ⟨y,b⟩ := (show copy h i x ∈ Set.range (copy h j) by rw [← e];exact Set.mem_range_self _)
      exact copy_index h i j _ _ b.symm
    · rintro ⟨t,g⟩
      obtain ⟨i,r⟩ := (components_iff h t).mp g
      exact ⟨i,Subtype.ext r⟩)

theorem count : Nat.card ↥(irreducibleComponents (glued h)) = n :=
  (Nat.card_congr (labels h).symm).trans (Nat.card_fin n)

end
end EPI.Incidence.Coble.Copies
