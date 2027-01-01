import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! I, 2.6. Disjoint blocks of regular parameters and the joint tangent map. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open Module IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
variable {ι : Type*} {J : ι → Type*}

section
/-! I, 2.6. First-order values and a basis preserving all old coordinates. -/
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {v : ι → V}

/-- Prescribing arbitrary values of a tangent vector on the given
cotangent entries is exactly linear independence of those entries. -/
theorem independent_of_values
    (h : ∀ f : ι → k, ∃ d : Module.Dual k V, ∀ i, d (v i) = f i) :
    LinearIndependent k v := by
  refine linearIndependent_iff'.mpr ?_
  intro s g e i hi
  obtain ⟨d,hd⟩ := h (fun j => if j = i then 1 else 0)
  have t := congrArg d e
  simpa [map_sum, map_smul, hd, hi] using t

theorem extend_entry (h : LinearIndependent k v) (i : ι) :
    (Basis.sumExtend h) (.inl i) = v i := by
  unfold Basis.sumExtend
  rw [Basis.reindex_apply, Basis.extend_apply_self]
  rfl

theorem values_of_independent (h : LinearIndependent k v) (f : ι → k) :
    ∃ d : Module.Dual k V, ∀ i, d (v i) = f i := by
  let g : ι ⊕ (Basis.sumExtendIndex h) → k := Sum.elim f (fun _ => 0)
  refine ⟨(Basis.sumExtend h).constr k g, fun i => ?_⟩
  exact (congrArg ((Basis.sumExtend h).constr k g) (extend_entry h i).symm).trans
    ((Basis.sumExtend h).constr_basis k g (.inl i))
end

section
/-! I, 2.6. Completion of actual entries to a regular system of parameters. -/
variable {α : Type*} (v : α → maximalIdeal R)

/-- A list of actual parameters has independent classes and generates
the maximal ideal. The size is recorded in Krull dimension. -/
def RegularParameters : Prop :=
  LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ v) ∧
  Submodule.span R (Set.range v) = ⊤ ∧
  (Nat.card α : WithBot ℕ∞) = ringKrullDim R

theorem parameters_of_basis
    (e : Basis α (ResidueField R) (CotangentSpace R))
    (h : ∀ i, (maximalIdeal R).toCotangent (v i) = e i) :
    RegularParameters v := by
  have he : ((maximalIdeal R).toCotangent ∘ v) = ⇑e := funext h
  refine ⟨he.symm ▸ e.linearIndependent, ?_, ?_⟩
  · apply CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, he, e.span_eq]
  · rw [← finrank_eq_nat_card_basis e]
    exact (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance

theorem parameters_extend
    (h : LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ v)) :
    ∃ (s : Set (CotangentSpace R)) (w : s → maximalIdeal R),
      RegularParameters (Sum.elim v w) := by
  let b := Basis.sumExtend h
  choose w hw using fun j : (Basis.sumExtendIndex h) =>
    (maximalIdeal R).toCotangent_surjective (b (.inr j))
  refine ⟨_, w, parameters_of_basis _ b ?_⟩
  rintro (i|j)
  · exact (extend_entry h i).symm
  · exact hw j
end

section
/-! I, 2.6. Simultaneous prescription is equivalent to disjoint parameter blocks. -/
variable (c : (i : ι) → J i → maximalIdeal R)

def entries (p : Σ i, J i) : maximalIdeal R := c p.1 p.2

/-- The differential of every section column is evaluated on the
same tangent vector at the base point. -/
def jointDifferential :
    Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
      ((i : ι) → J i → ResidueField R) where
  toFun d i j := d ((maximalIdeal R).toCotangent (c i j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ParameterBlocks : Prop :=
  ∃ (s : Set (CotangentSpace R)) (w : s → maximalIdeal R),
    RegularParameters (Sum.elim (entries c) w)

theorem blocks_iff_independent :
    ParameterBlocks c ↔ LinearIndependent (ResidueField R)
      ((maximalIdeal R).toCotangent ∘ entries c) := by
  refine ⟨?_,parameters_extend _⟩
  rintro ⟨s,w,h⟩
  exact h.1.comp Sum.inl Sum.inl_injective

theorem blocks_iff_surjective :
    ParameterBlocks c ↔ Function.Surjective (jointDifferential c) := by
  rw [blocks_iff_independent]
  constructor
  · intro h y
    obtain ⟨d,z⟩ := values_of_independent h (fun p => y p.1 p.2)
    exact ⟨d,funext fun i => funext fun j => z ⟨i,j⟩⟩
  · intro h
    apply independent_of_values
    intro f
    obtain ⟨d,z⟩ := h (fun i j => f ⟨i,j⟩)
    exact ⟨d,fun p => congrFun (congrFun z p.1) p.2⟩

theorem ParameterBlocks.disjoint {c : (i : ι) → J i → maximalIdeal R}
    (h : ParameterBlocks c) {i j : ι} (hi : i ≠ j) :
    Disjoint (Set.range (c i)) (Set.range (c j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,u⟩
  have p := (blocks_iff_independent c).mp h
  exact hi (congrArg Sigma.fst (p.injective (a₁:=⟨i,x⟩) (a₂:=⟨j,y⟩)
    (congrArg (maximalIdeal R).toCotangent u.symm)))
end

end
end EPI.Incidence.NormalDirections
