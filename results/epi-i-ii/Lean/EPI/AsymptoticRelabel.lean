import EPI.AsymptoticOrient
import BiranIIRenamePlane

/-! A finite union of compact sets suffices for every possible labeling. Preserve the three ordered directions. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {I J : Type*}

def switch (J : Type*) (p : I → Four) : Equiv.Perm (Labels J I) :=
  Equiv.sumCongr (Equiv.refl J) (Equiv.prodCongrRight p)

abbrev Symmetries (J I : Type*) :=
  {e : Equiv.Perm (Labels J I) // ∀ x, transform (x ∘ e) = transform x}

theorem global_orientation (m : Labels J I → ℕ) :
    ∃ e : Symmetries J I, ∀ i, oriented (block (m ∘ e.val) i) := by
  choose e a b using fun i => orient (block m i)
  have t (x : Input J I) : transform (x ∘ switch J e) = transform x := by
    funext i
    rcases i with j|⟨i,k⟩
    · rfl
    · exact congrFun (a i (fun h => x (.inr (i,h)))) k
  exact ⟨⟨switch J e,t⟩,b⟩

variable [Fintype I] [Fintype J]

def orbit (Q : Set (Input J I)) :=
  ⋃ e : Symmetries J I, (fun x => x ∘ e.val) '' Q

theorem orbit_compact {Q : Set (Input J I)} (c : IsCompact Q) : IsCompact (orbit Q) := by
  classical
  apply isCompact_iUnion
  exact fun e => c.image (by exact continuous_pi (fun i => continuous_apply (e.val i)))

theorem orbit_conditions {K : Type*} [Field K] [CharZero K] {Q : Set (Input J I)}
    {u : J ⊕ I → K × K} {f : I → Cluster K}
    (h : ∀ x ∈ Q, DegreeCase x ∧ Neighborhood u f (transform x)) :
    ∀ y ∈ orbit Q, DegreeCase y ∧ Neighborhood u f (transform y) := by
  intro y hy
  obtain ⟨e,a,b,rfl⟩ := Set.mem_iUnion.mp hy
  obtain ⟨t,g⟩ := h a b
  have w : countSq (a ∘ e.val) = countSq a := Equiv.sum_comp _ (fun i => (a i)^2)
  rw [e.property]
  refine ⟨⟨w.trans t.sphere,?_,?_⟩,g⟩
  · rw [e.property]; exact t.positive
  · rw [e.property]; exact t.margin

variable {D D' : Type*} [Fintype D] [Fintype D'] (e : D' ≃ D) (m : D → ℕ)

theorem reindex_radius : radius (m ∘ e) = radius m := by
  have h : normSq (m ∘ e) = normSq m := Equiv.sum_comp e (fun i => (m i)^2)
  rw [radius,h,radius]

theorem reindex_unit : unit (m ∘ e) = unit m ∘ e := by
  rw [unit,reindex_radius]
  rfl

theorem reindex_exact {L : Type*} [Field L] [CharZero L] (h : Simultaneous L (m ∘ e)) :
    Simultaneous L m := by
  apply same_tuple
  intro d
  have a : genericExact L (m ∘ e) (d+1) := by
    obtain ⟨P,y,t⟩ := h
    exact ⟨P,y,fun p v => ⟨(t p v).1,(t p v).2 _⟩⟩
  simpa only [Function.comp_assoc,e.self_comp_symm,Function.comp_id] using
    rename_exact e.symm _ a

end
end EPI.Quartet.Asymptotic
