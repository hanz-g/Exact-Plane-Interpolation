import EPIPaperICommonNodeCharacterValues

/-! I, §§7.1, 7.5. Descend arbitrary vectors through the twisted node, both when no coordinate is invariant and when a primitive invariant value is prescribed. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Componentwise lifting and primitivity of an equivariant vector are detected by the invariant coordinates alone. -/
variable {ι : Type*} {R D : ι → ℕ} {f g : ι → PowerSeries K}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)
    (hr : ∀ i, R i < m) (hd : ∀ i, D i < m)
    (balance : ∀ i, m ∣ R i + D i)

def Compatible (R : ι → ℕ) (f g : ι → PowerSeries K) : Prop :=
  ∀ i, R i = 0 → (f i).constantCoeff = (g i).constantCoeff

def Nonvanishing (R : ι → ℕ) (f : ι → PowerSeries K) : Prop :=
  ∃ i, R i = 0 ∧ (f i).constantCoeff ≠ 0

include h hr hd balance in
theorem primitive_chart_iff :
    (∃ l : ι → CompletedChart K,
      (∀ i, Realizes ξ hm (R i) (D i) (f i) (g i) (l i)) ∧ ∃ i, IsUnit (l i)) ↔
      Compatible R f g ∧ Nonvanishing R f := by
  have a := fun i => chart_lift_iff h hm (hr i) (hd i) (balance i) (f i) (g i)
  constructor
  · rintro ⟨l,p,i,u⟩
    exact ⟨fun j => (a j).mp ⟨_,p j⟩,i,((p i).isUnit_iff (hr i)).mp u⟩
  · rintro ⟨p,i,u⟩
    choose l hl using fun j => (a j).mpr (p j)
    exact ⟨l,hl,i,((hl i).isUnit_iff (hr i)).mpr u⟩
end

section
/-! A compatible tuple with nonzero invariant value gives exactly one primitive vector on the special twisted chart. The lift to the family need not be unique. -/
variable {ι : Type*} {R D : ι → ℕ} {f g : ι → PowerSeries K}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)
    (hr : ∀ i, R i < m) (hd : ∀ i, D i < m)
    (balance : ∀ i, m ∣ R i + D i)

def VectorOnNode (ξ : K) (hm : m ≠ 0) (R D : ι → ℕ) (f g : ι → PowerSeries K)
    (u : ι → SpecialChart K) : Prop :=
  ∃ l : ι → CompletedChart K, (∀ i, Realizes ξ hm (R i) (D i) (f i) (g i) (l i)) ∧
    ∀ i, specialize K (l i) = u i

theorem VectorOnNode.unique {u v : ι → SpecialChart K}
    (p : VectorOnNode ξ hm R D f g u) (q : VectorOnNode ξ hm R D f g v) : u = v := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,c,d⟩ := q
  exact funext fun i => (b i).symm.trans (((a i).same_special hm (c i)).trans (d i))

include h hr hd balance in
theorem primitive_node_iff :
    (∃! u : ι → SpecialChart K, VectorOnNode ξ hm R D f g u ∧ ∃ i, IsUnit (u i)) ↔
      Compatible R f g ∧ Nonvanishing R f := by
  rw [← primitive_chart_iff h hm hr hd balance]
  constructor
  · rintro ⟨u,⟨⟨l,p,q⟩,i,t⟩,_⟩
    rw [← q] at t
    exact ⟨l,p,i,((p i).isUnit_iff (hr i)).mpr (((p i).special_unit_iff (hr i)).mp t)⟩
  · rintro ⟨l,p,i,t⟩
    have w : VectorOnNode ξ hm R D f g (fun j => specialize K (l j)) :=
      ⟨l,p,fun _ => rfl⟩
    exact ⟨_,⟨w,i,t.map (specialize K)⟩,fun _ e => e.1.unique hm w⟩
end

section
/-! The vector-valued conductor equation, including sections that vanish at the node. -/
variable {ι : Type*} {R D : ι → ℕ} {f g : ι → PowerSeries K}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)
    (hr : ∀ i, R i < m) (hd : ∀ i, D i < m)
    (balance : ∀ i, m ∣ R i + D i)

include h hr hd balance in
theorem node_iff :
    (∃! u : ι → SpecialChart K, VectorOnNode ξ hm R D f g u) ↔ Compatible R f g := by
  have a := fun i => chart_lift_iff h hm (hr i) (hd i) (balance i) (f i) (g i)
  constructor
  · rintro ⟨_,⟨_,p,_⟩,_⟩ i
    exact (a i).mp ⟨_,p i⟩
  · intro p
    choose l hl using fun j => (a j).mpr (p j)
    have w : VectorOnNode ξ hm R D f g (fun j => specialize K (l j)) :=
      ⟨l,hl,fun _ => rfl⟩
    exact ⟨_,w,fun _ e => e.unique hm w⟩

def value (K : Type*) [Field K] : SpecialChart K →+* K :=
  PowerSeries.constantCoeff.comp ((RingHom.fst (PowerSeries K) (PowerSeries K)).comp
    (specialBranches K))

include hr in
theorem VectorOnNode.value_eq {u : ι → SpecialChart K}
    (p : VectorOnNode ξ hm R D f g u) (i : ι) :
    value K (u i) = if R i = 0 then (f i).constantCoeff else 0 := by
  obtain ⟨l,q,t⟩ := p
  rw [← t]
  change (branch K 0 (l i)).constantCoeff = _
  rw [(q i).2.1,regular_value hm (hr i)]
end

section
/-! With no zero residue every pair of coarse columns descends uniquely and the closed vector vanishes, independently of the gluing constants. -/
variable {ι : Type*} {R D : ι → ℕ} {f g : ι → PowerSeries K}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)
    (hr : ∀ i, R i < m) (hd : ∀ i, D i < m)
    (balance : ∀ i, m ∣ R i + D i)

include h hr hd balance in
theorem no_invariant (n : ∀ i, R i ≠ 0) (f g : ι → PowerSeries K) :
    ∃! u : ι → SpecialChart K, VectorOnNode ξ hm R D f g u ∧ ∀ i, value K (u i) = 0 := by
  obtain ⟨u,p,q⟩ := (node_iff (f:=f) (g:=g) h hm hr hd balance).mpr
    (fun i z => (n i z).elim)
  refine ⟨u,⟨p,?_⟩,fun _ e => q _ e.1⟩
  intro i
  rw [p.value_eq hm hr,ite_eq_right (n i)]

include h hr hd balance in
theorem prescribed_invariant [DecidableEq ι] (j : ι) (z : R j = 0)
    (left : ∀ i, R i = 0 → (f i).constantCoeff = if i = j then 1 else 0)
    (right : ∀ i, R i = 0 → (g i).constantCoeff = if i = j then 1 else 0) :
    ∃! u : ι → SpecialChart K, VectorOnNode ξ hm R D f g u ∧ ∃ i, IsUnit (u i) := by
  refine (primitive_node_iff h hm hr hd balance).mpr ⟨?_,j,z,?_⟩
  · exact fun i a => (left i a).trans (right i a).symm
  · simp [left j z]
end

end
end EPI.Incidence.Coble.TwistedNode
