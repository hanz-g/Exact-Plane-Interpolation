import EPI.CriteriaSplit

/-! Read the two disjoint-subset maximizers directly on the clipped
orders. No cases are lost when a subtype is empty. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {K I J : Type*} [Field K] (q : I → Cluster K)

variable [DecidableEq I] (X Y : Finset (Odd q)) (S T : Finset (Even q))

def minus := orderAt q X ∅ S
def plus := orderAt q ∅ Y T

omit [DecidableEq I] in
theorem occur {P : I → Prop} (R : Finset (Subtype P)) (i : Subtype P) :
    (∃ t : R, t.val.val = i.val) ↔ i ∈ R := by
  constructor
  · rintro ⟨x,e⟩
    exact (Subtype.ext e : x.val = i) ▸ x.property
  exact fun h => ⟨⟨i,h⟩,rfl⟩

omit [DecidableEq I] in
theorem excluded (i : Even q) (Y : Finset (Odd q)) :
    ¬∃ t : Y, t.val.val = i.val := by
  rintro ⟨t,h⟩
  exact opposite q i t.val h.symm

omit [DecidableEq I] in
theorem excluded' (i : Odd q) (S : Finset (Even q)) :
    ¬∃ t : S, t.val.val = i.val := by
  rintro ⟨t,h⟩
  exact opposite q t.val i h

theorem even_at (i : Even q) :
    orderAt q X Y S i.val =
      if i ∈ S then (q i.val).orders.up else (q i.val).orders := by
  classical
  simp only [orderAt,raises,lowers,excluded q i,occur,ite_false,false_or]

theorem odd_minus (i : Odd q) :
    minus q X S i.val =
      if i ∈ X then (q i.val).orders.up else (q i.val).orders := by
  classical
  simp only [minus,orderAt,raises,lowers,occur,excluded' q i,or_false,
    Finset.notMem_empty,ite_false]

theorem odd_plus (i : Odd q) :
    plus q Y T i.val =
      if i ∈ Y then (q i.val).orders.down else (q i.val).orders := by
  classical
  simp only [plus,orderAt,raises,lowers,occur,excluded' q i,or_false,
    Finset.notMem_empty,ite_false]

end
end EPI.Quartet.Criteria
