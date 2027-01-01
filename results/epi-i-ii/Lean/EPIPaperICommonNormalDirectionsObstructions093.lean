import EPIPaperICommonNormalDirectionsFirstOrder093

/-! I, 2.6. Simultaneous prescription for the actual section complexes. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open Module IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
variable {ι : Type*} {J : ι → Type*}

section
/-! I, 2.6. Identifying the residual coordinates with the actual first cohomology. -/
open scoped TensorProduct
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I L : Type*} {f : M →ₗ[R] N}
variable (D : Reduction f I L)

/-- Projection on the residual coordinates of the special fibre. -/
def Reduction.project : (ResidueField R ⊗[R] N) →ₗ[ResidueField R] (L → ResidueField R) :=
  LinearMap.pi (fun j => (D.target.baseChange (ResidueField R)).coord (.inr j))

theorem Reduction.annihilate (x : ResidueField R ⊗[R] M) :
    D.project (special f x) = 0 := by
  funext j
  change (D.target.baseChange (ResidueField R)).repr (f.baseChange _ x) (.inr j) = 0
  rw [D.residual,ResidueField.algebraMap_eq,
    (residue_eq_zero_iff _).mpr (D.column j).property,mul_zero]

theorem Reduction.image [Finite I] :
    LinearMap.range (special f) = LinearMap.ker D.project := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact D.annihilate x
  · intro y hy
    let a : Fin 1 ⊕ I → ResidueField R :=
      Sum.elim (fun _ => 0) (fun i => (D.target.baseChange (ResidueField R)).repr y (.inl i))
    let x := (D.source.baseChange (ResidueField R)).equivFun.symm a
    have w : ∀ u, (D.source.baseChange (ResidueField R)).repr x u = a u :=
      fun u => congrFun ((D.source.baseChange (ResidueField R)).equivFun.apply_symm_apply a) u
    refine ⟨x,?_⟩
    apply (D.target.baseChange (ResidueField R)).repr.injective
    ext u
    rcases u with i|j
    · rw [special,D.pivot_formula,first,w,w]
      change _ * 0 + _ = _
      rw [mul_zero,zero_add]
      rfl
    · exact congrFun ((D.annihilate x).trans (LinearMap.mem_ker.mp hy).symm) j

theorem Reduction.project_surjective [Finite I] [Finite L] :
    Function.Surjective D.project := by
  intro y
  let d := D.target.baseChange (ResidueField R)
  let a : I ⊕ L → ResidueField R := Sum.elim (fun _ => 0) y
  exact ⟨d.equivFun.symm a,funext fun j => congrFun (d.equivFun.apply_symm_apply a) (.inr j)⟩

variable [Finite I] [Finite L]

def Reduction.coker :
    ((ResidueField R ⊗[R] N) ⧸ LinearMap.range (special f)) ≃ₗ[ResidueField R]
      (L → ResidueField R) :=
  (Submodule.quotEquivOfEq _ _ D.image).trans
    (D.project.quotKerEquivOfSurjective D.project_surjective)

theorem Reduction.coker_apply (y : ResidueField R ⊗[R] N) :
    D.coker (Submodule.Quotient.mk y) = D.project y := rfl
end

section
/-! I, 2.6. The realized class is characterized by every first-order lift. -/
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I L : Type*} {f : M →ₗ[R] N}
open scoped TensorProduct
open TrivSqZeroExt
variable (D : Reduction f I L)
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (d : Module.Dual (ResidueField R) (CotangentSpace R))
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module

theorem Reduction.error_iff (v : L → ResidueField R) :
    D.Error (tangentMap s hs d) v ↔ D.obstruction d = v := by
  let _ := (tangentMap s hs d).toAlgebra
  refine ⟨fun h => ?_, fun h => h ▸ D.error_obstruction s hs d⟩
  let x := (D.source.baseChange (DualNumber (ResidueField R))) (.inl 0)
  have hx : fst (D.first x) = 1 := by
    dsimp only [first,x]
    rw [Basis.repr_self,Finsupp.single_eq_same]
    rfl
  funext j
  exact congrArg TrivSqZeroExt.snd
    ((D.error_obstruction s hs d x hx j).symm.trans (h x hx j))

variable [Finite I] [Finite L]

/-- The connecting class in the cokernel of the closed differential. -/
def Reduction.boundary :
    Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
      ((ResidueField R ⊗[R] N) ⧸ LinearMap.range (special f)) :=
  D.coker.symm.toLinearMap.comp D.obstruction

theorem Reduction.boundary_iff (v : (ResidueField R ⊗[R] N) ⧸ LinearMap.range (special f)) :
    D.Error (tangentMap s hs d) (D.coker v) ↔ D.boundary d = v := by
  rw [D.error_iff]
  exact (D.coker.symm_apply_eq).symm
end

section
/-! I, 2.6. Arbitrary collections of classes and a single base direction. -/
open scoped TensorProduct
variable {U V P : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (U i)] [∀ i, Module R (V i)]
  {F : (i : ι) → U i →ₗ[R] V i} [∀ i, Finite (P i)] [∀ i, Finite (J i)]
  (B : (i : ι) → Reduction (F i) (P i) (J i))

abbrev HOne (F : (i : ι) → U i →ₗ[R] V i) (i : ι) :=
  (ResidueField R ⊗[R] V i) ⧸ LinearMap.range (special (F i))

/-- All obstructions are evaluated on one direction of the same base. -/
def jointBoundary :
    Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
      ((i : ι) → HOne F i) :=
  LinearMap.pi (fun i => (B i).boundary)

theorem jointBoundary_coordinates
    (d : Module.Dual (ResidueField R) (CotangentSpace R)) (i : ι) :
    (B i).coker (jointBoundary B d i) = jointDifferential (fun j => (B j).column) d i :=
  (B i).coker.apply_symm_apply ((B i).obstruction d)

theorem parameters_iff_joint :
    ParameterBlocks (fun i => (B i).column) ↔ Function.Surjective (jointBoundary B) := by
  rw [blocks_iff_surjective]
  constructor
  · intro h v
    obtain ⟨d,hd⟩ := h (fun i => (B i).coker (v i))
    refine ⟨d,funext fun i => (B i).coker.injective ?_⟩
    exact (jointBoundary_coordinates B d i).trans (congrFun hd i)
  · intro h v
    obtain ⟨d,hd⟩ := h (fun i => (B i).coker.symm (v i))
    refine ⟨d,funext fun i => ?_⟩
    rw [← jointBoundary_coordinates,hd]
    exact (B i).coker.apply_symm_apply _

variable (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))

def Prescribe : Prop :=
  ∀ v : (i : ι) → HOne F i, ∃ d, ∀ i, (B i).Error (tangentMap s hs d) ((B i).coker (v i))

theorem prescribe_iff :
    Prescribe B s hs ↔ Function.Surjective (jointBoundary B) := by
  unfold Prescribe Function.Surjective
  simp only [Reduction.boundary_iff, funext_iff,jointBoundary,LinearMap.pi_apply]

theorem parameters_iff_prescribe :
    ParameterBlocks (fun i => (B i).column) ↔ Prescribe B s hs :=
  (parameters_iff_joint B).trans (prescribe_iff B s hs).symm
end

section
/-! I, 2.6. All section tests together, at a rational base point. -/
open scoped TensorProduct
variable {U V P : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (U i)] [∀ i, Module R (V i)]
  {F : (i : ι) → U i →ₗ[R] V i}
variable [∀ i, Module.Finite R (U i)] [∀ i, Module.Finite R (V i)]
  [∀ i, Module.Free R (U i)] [∀ i, Module.Free R (V i)]

/-- The local assertion for an arbitrary collection of finite free
section complexes, with no presentation or pivot data in the input. -/
theorem simultaneous_tests
    (h : ∀ i, finrank (ResidueField R) (LinearMap.ker (special (F i))) = 1)
    (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R)) :
    ∃ (p : (i : ι) → Set (ResidueField R ⊗[R] U i))
      (l : (i : ι) → Set (ResidueField R ⊗[R] V i))
      (_p : ∀ i, Fintype (p i)) (_l : ∀ i, Fintype (l i))
      (B : (i : ι) → Reduction (F i) (p i) (l i)),
      (∀ i, Nat.card (l i) = finrank (ResidueField R) (HOne F i)) ∧
      (∀ (A : Type*) [CommRing A] [Algebra R A] [IsLocalRing A]
        [IsLocalHom (algebraMap R A)] (i : ι),
        (B i).GeneratorLift A ↔ (testIdeal (B i).column).map (algebraMap R A) = ⊥) ∧
      (Prescribe B s hs ↔ Function.Surjective (jointBoundary B)) ∧
      (Prescribe B s hs ↔ ParameterBlocks (fun i => (B i).column)) := by
  choose p l e using fun i => single_column (h i)
  let B := fun i => Classical.choice (e i)
  have fp : ∀ i, Finite (p i) := fun i => by
    have := Module.Finite.finite_basis (B i).source
    exact Finite.of_injective (Sum.inr : p i → Fin 1 ⊕ p i) Sum.inr_injective
  have fl : ∀ i, Finite (l i) := fun i => by
    have := Module.Finite.finite_basis (B i).target
    exact Finite.of_injective (Sum.inr : l i → p i ⊕ l i) Sum.inr_injective
  let _ : ∀ i, Fintype (p i) := fun i => Fintype.ofFinite _
  let _ : ∀ i, Fintype (l i) := fun i => Fintype.ofFinite _
  refine ⟨p,l,‹∀ i, Fintype (p i)›,‹∀ i, Fintype (l i)›,B,
    fun i => (B i).dimension (h i),?_,prescribe_iff B s hs,(parameters_iff_prescribe B s hs).symm⟩
  intro A _ _ _ _ i
  exact (B i).lift_iff A
end

end
end EPI.Incidence.NormalDirections
