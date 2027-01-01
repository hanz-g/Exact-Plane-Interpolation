import EPIPaperICommonNormalDirectionsPresentation093

/-! I, 2.6. The original kernel and its generator after arbitrary local tests. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open Module IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
variable {ι : Type*} {J : ι → Type*}

section
/-! I, 2.6. Block formulas after arbitrary, possibly nonflat, change of base. -/
open scoped TensorProduct
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I L : Type*} {f : M →ₗ[R] N}
variable (D : Reduction f I L) (A : Type*) [CommRing A] [Algebra R A]

def Reduction.pivotCoordinate : I ⊕ L → A ⊗[R] M →ₗ[A] A :=
  Sum.elim (fun i => (D.source.baseChange A).coord (.inr i)) (fun _ => 0)

/-- Coordinate by coordinate formula over every base algebra. In the
cokernel directions only the single residual column remains. -/
theorem Reduction.compute (u : I ⊕ L) :
    ((D.target.baseChange A).coord u).comp (f.baseChange A) =
      algebraMap R A (D.value u) • (D.source.baseChange A).coord (.inl 0) +
        D.pivotCoordinate A u := by
  apply (D.source.baseChange A).ext
  rintro (a|i)
  · have : a = 0 := Subsingleton.elim _ _
    subst a
    rw [LinearMap.comp_apply,Basis.coord_apply,Basis.baseChange_apply,
      LinearMap.baseChange_tmul,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
    cases u <;> simp [pivotCoordinate, value, Basis.coord_apply,
      ← Basis.baseChange_apply, Algebra.smul_def]
  · rw [LinearMap.comp_apply,Basis.coord_apply,Basis.baseChange_apply,
      LinearMap.baseChange_tmul,D.pivot,← Basis.baseChange_apply]
    cases u <;> simp [pivotCoordinate,Basis.coord_apply,← Basis.baseChange_apply,
      Finsupp.single_apply]

variable {A}

def Reduction.first (x : A ⊗[R] M) : A :=
  (D.source.baseChange A).repr x (.inl 0)

theorem Reduction.residual (x : A ⊗[R] M) (j : L) :
    (D.target.baseChange A).repr (f.baseChange A x) (.inr j) =
      D.first x * algebraMap R A (D.column j) := by
  have a := D.compute A (.inr j)
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    pivotCoordinate, Sum.elim_inr,LinearMap.zero_apply, add_zero, Basis.coord_apply,
    smul_eq_mul, first, column, mul_comm] using DFunLike.congr_fun a x

theorem Reduction.pivot_formula (x : A ⊗[R] M) (i : I) :
    (D.target.baseChange A).repr (f.baseChange A x) (.inl i) =
      algebraMap R A (D.value (.inl i)) * D.first x +
        (D.source.baseChange A).repr x (.inr i) := by
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    pivotCoordinate, Sum.elim_inl, Basis.coord_apply, smul_eq_mul, first] using
      DFunLike.congr_fun (D.compute A (.inl i)) x
end

section
/-! I, 2.6. A canonical lift with all pivot equations solved. -/
open scoped TensorProduct
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I L : Type*} {f : M →ₗ[R] N}
variable (D : Reduction f I L) {A : Type*} [CommRing A] [Algebra R A]
variable [Fintype I]

/-- Given the coefficient in the original kernel direction, there is
exactly one way to solve all the equations in the identity block. -/
def Reduction.correct (a : A) : A ⊗[R] M :=
  (D.source.baseChange A).equivFun.symm
    (Sum.elim (fun _ => a) (fun i => -(algebraMap R A (D.value (.inl i)) * a)))

theorem Reduction.correct_repr (a : A) (u : Fin 1 ⊕ I) :
    (D.source.baseChange A).repr (D.correct a) u =
      Sum.elim (fun _ => a) (fun i => -(algebraMap R A (D.value (.inl i)) * a)) u :=
  congrFun ((D.source.baseChange A).equivFun.apply_symm_apply _) u

theorem Reduction.correct_first (a : A) : D.first (D.correct a) = a :=
  D.correct_repr a (.inl 0)

theorem Reduction.correct_of_kernel {x : A ⊗[R] M}
    (h : f.baseChange A x = 0) : D.correct (D.first x) = x := by
  apply (D.source.baseChange A).repr.injective
  ext u
  rw [D.correct_repr]
  rcases u with a|i
  · rw [show a = 0 from Subsingleton.elim _ _]
    rfl
  · have t := D.pivot_formula x i
    rw [h,map_zero,Finsupp.zero_apply] at t
    exact (eq_neg_of_add_eq_zero_right t.symm).symm

theorem Reduction.correct_in_kernel (a : A) :
    f.baseChange A (D.correct a) = 0 ↔
      a ∈ ((testIdeal D.column).map (algebraMap R A)).annihilator := by
  rw [← kernel_column,LinearMap.mem_ker]
  constructor
  · intro h
    funext j
    have t := D.residual (D.correct a) j
    rw [D.correct_first,h,map_zero,Finsupp.zero_apply] at t
    exact t.symm
  · intro h
    apply (D.target.baseChange A).repr.injective
    ext u
    rw [map_zero,Finsupp.zero_apply]
    rcases u with i|j
    · rw [D.pivot_formula,D.correct_first,D.correct_repr,Sum.elim_inr,add_neg_cancel]
    · rw [D.residual,D.correct_first]
      exact congrFun h j
end

section
/-! I, 2.6. Identification of the full kernel and the test for lifting its generator. -/
open scoped TensorProduct
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I L : Type*} {f : M →ₗ[R] N}
variable (D : Reduction f I L) (A : Type*) [CommRing A] [Algebra R A]
variable [Fintype I]

/-- This identifies the full kernel before cancellation, including
torsion over a nonreduced test ring. -/
def Reduction.kernel_equiv :
    LinearMap.ker (f.baseChange A) ≃ₗ[A]
      ((testIdeal D.column).map (algebraMap R A)).annihilator where
  toFun x := ⟨D.first x.val, (D.correct_in_kernel _).mp (by
    rw [D.correct_of_kernel (LinearMap.mem_ker.mp x.property)]
    exact x.property)⟩
  invFun a := ⟨D.correct a.val,(D.correct_in_kernel _).mpr a.property⟩
  left_inv x := Subtype.ext (D.correct_of_kernel x.property)
  right_inv a := Subtype.ext (D.correct_first a.val)
  map_add' x y := Subtype.ext (map_add ((D.source.baseChange A).coord (.inl 0)) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul ((D.source.baseChange A).coord (.inl 0)) r x.val)

variable [IsLocalRing A] [IsLocalHom (algebraMap R A)]

/-- Reduction of the entire vector agrees with the chosen special
generator, with zero in every other coordinate. -/
def Reduction.GeneratorLift : Prop :=
  ∃ x : A ⊗[R] M, f.baseChange A x = 0 ∧ residue A (D.first x) = 1 ∧
    ∀ i, residue A ((D.source.baseChange A).repr x (.inr i)) = 0

theorem Reduction.lift_iff :
    D.GeneratorLift A ↔ (testIdeal D.column).map (algebraMap R A) = ⊥ := by
  rw [← lift_generator_iff, kernel_column]
  constructor
  · rintro ⟨x,hx,r,_⟩
    let y := D.kernel_equiv A ⟨x,hx⟩
    exact ⟨y.val,y.property,r⟩
  · rintro ⟨a,h,r⟩
    refine ⟨D.correct a,(D.correct_in_kernel _).mpr h,by rw [D.correct_first,r],?_⟩
    intro i
    have z := map_nonunit (algebraMap R A) (D.value _) (D.value_mem (.inl i))
    rw [D.correct_repr,Sum.elim_inr,map_neg,map_mul,
      (residue_eq_zero_iff _).mpr z,zero_mul,neg_zero]
end

end
end EPI.Incidence.NormalDirections
