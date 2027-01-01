import EPILinearConormalFamily

/-! I, 2.6. Arbitrarily many conormal extensions in one first-order deformation. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized EPI.ExtRow
open scoped AlgebraicGeometry
universe u v w t
variable {K : Type u} [Field K] {X Z : Scheme.{u}} [Z.Over (Spec (.of K))]
  {V : Type v} [AddCommGroup V] [Module K V] {J : Type w} {A : Type t}
  {i : Z ⟶ X} {M : J → Z.Modules} (d : V → Direction i)
  (P : ∀ j, LiftedLine d (M j)) (C : ∀ j, Realized K (M j))

section
/-! I, 2.6. Actual conormal extensions on one family for any collection of curves. -/
omit [AddCommGroup V] [Module K V] in
/-- The central curve in the common first-order total space gives a
short exact row on each curve. The middle sheaves are the actual
pullbacks of the composite ideals. -/
theorem actual_rows [IsIntegral Z] [∀ v, IsClosedImmersion (d v).j] :
    ∃ E : V → (j : J) → (C j).rows, ∀ v j,
      (E v j).E = (C j).inFamily (d v).j ∧
      (C j).cls (E v j) = familyClass d (P j) (C j) v ∧
      (∀ R : (C j).rows, (∃! e, (E v j).Fixed R e) ↔
        familyClass d (P j) (C j) v = (C j).cls R) ∧
      (familyClass d (P j) (C j) v = 0 ↔ extendsIn d (P j) (C j) v) := by
  let row : ∀ (v : V) (j : J),
      ∃ S : (C j).rows, S.E = (C j).inFamily (d v).j ∧
        (C j).cls S = familyClass d (P j) (C j) v := by
    intro v j
    obtain ⟨a,b,z,r,h,_⟩ := family_row d (P j) (C j) v
    exact ⟨⟨_,a,b,z,r⟩,rfl,h.symm⟩
  choose E h using row
  refine ⟨E,fun v j => ⟨(h v j).1,(h v j).2,?_,family_zero d (P j) (C j) v⟩⟩
  intro R
  rw [← (h v j).2]
  exact classify_rigid (C j).cartier (C j).rigid _ _

omit [AddCommGroup V] [Module K V] in
theorem prescribe_rows (E : V → (j : J) → (C j).rows) :
    (∀ T : (j : J) → (C j).rows, ∃ v, ∀ j, ∃! e, (E v j).Fixed (T j) e) ↔
    Function.Surjective (fun v j => (C j).cls (E v j)) := by
  constructor
  · intro h x
    obtain ⟨v,hv⟩ := h (fun j => (C j).representative (x j))
    refine ⟨v,funext fun j => ?_⟩
    exact ((classify_rigid (C j).cartier (C j).rigid _ _).mp (hv j)).trans
      ((C j).cls_rep (x j))
  · intro h T
    obtain ⟨v,hv⟩ := h (fun j => (C j).cls (T j))
    exact ⟨v,fun j => (classify_rigid (C j).cartier (C j).rigid _ _).mpr (congrFun hv j)⟩
end

section
/-! I, 2.6. One joint linear map of actual conormal extensions in any marked family. -/
abbrev groupModule {k : Type u} [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {L : Y.Modules} (A : Realized k L) : Module k A.group := by
  let _ := overClosed k A.ideal
  infer_instance

variable [IsIntegral Z] [IsClosedImmersion i] [∀ v, IsClosedImmersion (d v).j]
  {s : A → Γ(X,⊤)} (t : A → V →ₗ[K] K)
  (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s)))
  (eval : ∀ v, (d v).Evaluates s t v)
include gen eval

omit [IsIntegral Z] [∀ v, IsClosedImmersion (d v).j] in
/-- Assemble the genuine restriction of the section obstruction
in every coordinate. The same global generators are used on all curves. -/
theorem family_component (j : J) :
    let _ := overClosed K (C j).ideal
    ∃ l : V →ₗ[K] (C j).group, ∀ v, l v = familyClass d (P j) (C j) v := by
  exact family_linear t gen d eval (P j) (C j)

/-- The geometric extension map with simultaneous targets. -/
theorem independent_extensions :
    letI _ : ∀ j, Module K (C j).group := fun j => groupModule (C j)
    ∃ (E : V → (j : J) → (C j).rows) (L : V →ₗ[K] ((j : J) → (C j).group)),
      (∀ v j, (E v j).E = (C j).inFamily (d v).j) ∧
      (∀ v j, L v j = (C j).cls (E v j)) ∧
      (∀ v j, L v j = familyClass d (P j) (C j) v) ∧
      (∀ v j, L v j = 0 ↔ extendsIn d (P j) (C j) v) ∧
      (Function.Surjective L ↔
        ∀ T : (j : J) → (C j).rows, ∃ v, ∀ j, ∃! e, (E v j).Fixed (T j) e) := by
  let _ : ∀ j, Module K (C j).group := fun j => groupModule (C j)
  obtain ⟨E,h⟩ := actual_rows d P C
  let l : (j : J) → V →ₗ[K] (C j).group :=
    fun j => Classical.choose (family_component d P C t gen eval j)
  have hf : ∀ j v, l j v = familyClass d (P j) (C j) v :=
    fun j => Classical.choose_spec (family_component d P C t gen eval j)
  let L := LinearMap.pi l
  have q : ∀ v j, L v j = (C j).cls (E v j) :=
    fun v j => (hf j v).trans (h v j).2.1.symm
  refine ⟨E,L,fun v j => (h v j).1,q,fun v j => hf j v,?_,?_⟩
  · intro v j
    exact (congrArg (· = 0) (hf j v)).to_iff.trans (h v j).2.2.2
  · exact (congrArg Function.Surjective
      (show ⇑L = (fun v j => (C j).cls (E v j)) from funext fun v => funext (q v))).to_iff.trans
        (prescribe_rows C E).symm
end

end
end EPI.Incidence.NormalDirections
