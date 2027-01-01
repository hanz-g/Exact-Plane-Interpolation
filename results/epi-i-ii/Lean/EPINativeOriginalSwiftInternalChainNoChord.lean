import EPI.FastContactsCycles

/-! The actual original labeled 16- and 6-circuits have no chord
between nonconsecutive internal vertices. Use the already verified
bijection of the full original label roster and the actual circuit
vertices, not a new graph or a new enumeration certificate. -/
namespace EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Marked
set_option autoImplicit false

private theorem original_joins_same_unordered_pair {α : Label} {A B C D : Vertex}
    (h : joins α A B) (g : joins α C D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  rcases h with h|h <;> rcases g with g|g
  · exact .inl ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩
  · exact .inr ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩
  · exact .inr ⟨h.2.trans g.2.symm,h.1.trans g.1.symm⟩
  exact .inl ⟨h.2.trans g.2.symm,h.1.trans g.1.symm⟩

theorem actual_original_long_internal_no_chord (i j : Fin 16)
    (hi : 0 < i.val) (hij : i.val + 1 < j.val) :
    ¬ ∃ α : Label, joins α (longVertices i) (longVertices j) := by
  rintro ⟨α,hα⟩
  obtain ⟨k,hk⟩ := walks.2.2.1.surjective α
  cases k with
  | inl k =>
    change longWalk k = α at hk
    rw [← hk] at hα
    have h := original_joins_same_unordered_pair hα (consecutive.1 k)
    have hkl := k.isLt
    have hil := i.isLt
    have hjl := j.isLt
    have hv := Fin.val_add_eq_ite k (1 : Fin 16)
    change (k+1).val = (if 16 ≤ k.val + 1 then k.val + 1 - 16 else k.val + 1) at hv
    rcases h with ⟨u,v⟩|⟨u,v⟩
    · have hu := congrArg Fin.val (vertices_simple.1 u)
      have hq := congrArg Fin.val (vertices_simple.1 v)
      split at hv <;> omega
    · have hu := congrArg Fin.val (vertices_simple.1 u)
      have hq := congrArg Fin.val (vertices_simple.1 v)
      split at hv <;> omega
  | inr k =>
    change shortWalk k = α at hk
    rw [← hk] at hα
    have h := original_joins_same_unordered_pair hα (consecutive.2 k)
    rcases h with ⟨u,_⟩|⟨u,_⟩
    · have hu := congrArg Fin.val ((vertices_simple.2.2 i k).mp u).1
      omega
    · have hu := congrArg Fin.val ((vertices_simple.2.2 i (k+1)).mp u).1
      omega

theorem actual_original_short_internal_no_chord (i j : Fin 6)
    (hi : 0 < i.val) (hij : i.val + 1 < j.val) :
    ¬ ∃ α : Label, joins α (shortVertices i) (shortVertices j) := by
  rintro ⟨α,hα⟩
  obtain ⟨k,hk⟩ := walks.2.2.1.surjective α
  cases k with
  | inl k =>
    change longWalk k = α at hk
    rw [← hk] at hα
    have h := original_joins_same_unordered_pair hα (consecutive.1 k)
    rcases h with ⟨u,_⟩|⟨u,_⟩
    · have hu := congrArg Fin.val ((vertices_simple.2.2 k i).mp u.symm).2
      omega
    · have hu := congrArg Fin.val ((vertices_simple.2.2 (k+1) i).mp u.symm).2
      omega
  | inr k =>
    change shortWalk k = α at hk
    rw [← hk] at hα
    have h := original_joins_same_unordered_pair hα (consecutive.2 k)
    have hkl := k.isLt
    have hil := i.isLt
    have hjl := j.isLt
    have hv := Fin.val_add_eq_ite k (1 : Fin 6)
    change (k+1).val = (if 6 ≤ k.val + 1 then k.val + 1 - 6 else k.val + 1) at hv
    rcases h with ⟨u,v⟩|⟨u,v⟩
    · have hu := congrArg Fin.val (vertices_simple.2.1 u)
      have hq := congrArg Fin.val (vertices_simple.2.1 v)
      split at hv <;> omega
    · have hu := congrArg Fin.val (vertices_simple.2.1 u)
      have hq := congrArg Fin.val (vertices_simple.2.1 v)
      split at hv <;> omega

end EPI.Incidence.Coble.FastContacts
