import EPIPaperICommonNormalDirectionsObstructions093
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! I 2.6. Section tests and the joint kernel criterion over a regular local base. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open Module IsLocalRing
open scoped Classical
universe u

section
/-! Paper I, Proposition 2.6. The tangent kernel criterion. -/
variable {k V G W : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup G] [Module k G]
  [AddCommGroup W] [Module k W] [FiniteDimensional k G] [FiniteDimensional k W]

/-- To prove surjectivity of the column differential it suffices that
its vanishing implies the vanishing of a known surjection of the same
target dimension. There is no choice of compatible bases, and the
source need not be finite dimensional. -/
theorem surjective_by_kernel (U : V →ₗ[k] G) (D : V →ₗ[k] W)
    (onto : Function.Surjective U) (dim : finrank k G = finrank k W)
    (zero : ∀ v, D v = 0 → U v = 0) : Function.Surjective D := by
  obtain ⟨g,hg⟩ := U.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have hi : Function.Injective (D.comp g) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    have z : (U.comp g) x = 0 := zero _ h
    rwa [hg,LinearMap.id_apply] at z
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi
  intro w
  obtain ⟨x,hx⟩ := hs w
  exact ⟨g x,hx⟩
end

section
/-! Paper I, Proposition 2.6. The common tangent kernel of a system of columns. -/
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
  {ι : Type*} [Fintype ι] {J G : ι → Type*} [∀ a, Fintype (J a)]
  [∀ a, AddCommGroup (G a)] [∀ a, Module (ResidueField R) (G a)]
  [∀ a, FiniteDimensional (ResidueField R) (G a)]

/-- Joint criterion. Comparing only *simultaneous* vanishing is enough,
even for different block sizes. In particular one need not choose any
basis of the normal cohomology. -/
theorem blocks_by_kernel (c : (a : ι) → J a → maximalIdeal R)
    (U : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R] ((a : ι) → G a))
    (onto : Function.Surjective U)
    (size : ∀ a, Nat.card (J a) = finrank (ResidueField R) (G a))
    (zero : ∀ v, jointDifferential c v = 0 → ∀ a, U v a = 0) : ParameterBlocks c := by
  apply (blocks_iff_surjective c).mpr
  refine surjective_by_kernel U _ onto ?_ (fun v hv => funext (zero v hv))
  rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Module.finrank_pi,← size a,Nat.card_eq_fintype_card]
end

section
/-! Paper I, Proposition 2.6. Parameter blocks via first-order lifts. -/
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
  {ι : Type*} [Fintype ι] {J G : ι → Type*} [∀ a, Fintype (J a)]
  [∀ a, AddCommGroup (G a)] [∀ a, Module (ResidueField R) (G a)]
  [∀ a, FiniteDimensional (ResidueField R) (G a)]
  {U W P : ι → Type*} [∀ a, AddCommGroup (U a)] [∀ a, AddCommGroup (W a)]
  [∀ a, Module R (U a)] [∀ a, Module R (W a)] [∀ a, Fintype (P a)]
  {F : (a : ι) → U a →ₗ[R] W a}
  (B : (a : ι) → Reduction (F a) (P a) (J a))
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))

/-- Agreement on the existence of first-order lifts, in just the
direction from the complexes to geometry, yields the complete set
of disjoint parameters. -/
theorem parameters_of_sections
    (L : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R] ((a : ι) → G a))
    (onto : Function.Surjective L)
    (size : ∀ a, Nat.card (J a) = finrank (ResidueField R) (G a))
    (lift : ∀ v, (∀ a, (B a).FirstOrderSection (tangentMap s hs v)) → ∀ a, L v a = 0) :
    ParameterBlocks (fun a => (B a).column) := by
  apply blocks_by_kernel _ L onto size
  intro v h
  apply lift
  intro a
  exact ((B a).firstOrder_iff s hs v).mpr (congrFun h a)
end

section
/-! Paper I, Proposition 2.6. Lifts detected by multiplication by epsilon. -/
open scoped TensorProduct
open TrivSqZeroExt
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I J : Type*} {f : M →ₗ[R] N} (D : Reduction f I J)

/-- Intrinsic first-order test, without fixing pivots, reduction maps,
or a generator of the special fibre. -/
def visible (f : M →ₗ[R] N) (φ : R →+* DualNumber (ResidueField R)) : Prop :=
  letI _ := φ.toAlgebra
  ∃ x : LinearMap.ker (f.baseChange (DualNumber (ResidueField R))),
    (inr (1 : ResidueField R) : DualNumber (ResidueField R)) • x ≠ 0

theorem section_visible (φ : R →+* DualNumber (ResidueField R))
    (h : D.FirstOrderSection φ) : visible f φ := by
  let _ := φ.toAlgebra
  obtain ⟨x,hx,a⟩ := h
  refine ⟨⟨x,hx⟩,fun hz => ?_⟩
  let y := (D.source.baseChange (DualNumber (ResidueField R))).coord (.inl 0)
  have hy := congrArg y (congrArg Subtype.val hz)
  change y ((inr (1 : ResidueField R) : DualNumber (ResidueField R)) • x) = y 0 at hy
  rw [map_smul,map_zero,smul_eq_mul] at hy
  have b := congrArg TrivSqZeroExt.snd hy
  change (y x).fst = 1 at a
  simp only [snd_mul,fst_inr,snd_inr,zero_smul,zero_add,a,MulOpposite.op_one,
    one_smul,snd_zero,one_ne_zero] at b
end

section
/-! Paper I, Proposition 2.6. Intrinsic section test over arbitrary base algebras. -/
open scoped TensorProduct
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
  {ι : Type*} [Fintype ι] {U W G : ι → Type*}
  [∀ a, AddCommGroup (U a)] [∀ a, AddCommGroup (W a)]
  [∀ a, Module R (U a)] [∀ a, Module R (W a)]
  [∀ a, Module.Finite R (U a)] [∀ a, Module.Finite R (W a)]
  [∀ a, Module.Free R (U a)] [∀ a, Module.Free R (W a)]
  [∀ a, AddCommGroup (G a)] [∀ a, Module (ResidueField R) (G a)]
  [∀ a, FiniteDimensional (ResidueField R) (G a)]
  (F : (a : ι) → U a →ₗ[R] W a)

/-- Disjoint blocks, including the kernel formula over every base
algebra and the generator test over every local test ring. -/
def SectionBlocks (F : (a : ι) → U a →ₗ[R] W a) (n : ι → ℕ) : Prop :=
  ∃ (p : (i : ι) → Set (ResidueField R ⊗[R] U i))
    (l : (i : ι) → Set (ResidueField R ⊗[R] W i))
    (_p : ∀ i, Fintype (p i)) (_l : ∀ i, Fintype (l i))
    (B : (i : ι) → Reduction (F i) (p i) (l i)),
    (∀ i, Nat.card (l i) = n i) ∧ ParameterBlocks (fun i => (B i).column) ∧
    (∀ (A : Type*) [CommRing A] [Algebra R A] (i : ι),
      Nonempty (LinearMap.ker ((F i).baseChange A) ≃ₗ[A]
        ((testIdeal (B i).column).map (algebraMap R A)).annihilator)) ∧
    (∀ (A : Type*) [CommRing A] [Algebra R A] [IsLocalRing A]
      [IsLocalHom (algebraMap R A)] (i : ι),
      (B i).GeneratorLift A ↔ (testIdeal (B i).column).map (algebraMap R A) = ⊥)

/-- This comparison only uses the action of epsilon on first-order
kernels. The special H¹ is compared with the obstruction target only
by dimension. -/
theorem blocks_of_visible (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
    (L : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R] ((a : ι) → G a))
    (onto : Function.Surjective L)
    (h₀ : ∀ a, finrank (ResidueField R) (LinearMap.ker (special (F a))) = 1)
    (h₁ : ∀ a, finrank (ResidueField R) (HOne F a) = finrank (ResidueField R) (G a))
    (lift : ∀ v, (∀ a, visible (F a) (tangentMap s hs v)) → ∀ a, L v a = 0) :
    SectionBlocks F (fun a => finrank (ResidueField R) (G a)) := by
  obtain ⟨p,l,fp,fl,B,card,test,_⟩ := simultaneous_tests h₀ s hs
  have size := fun a => (card a).trans (h₁ a)
  refine ⟨p,l,fp,fl,B,size,parameters_of_sections B s hs L onto size ?_,
    fun A _ _ a => ⟨(B a).kernel_equiv A⟩,test⟩
  exact fun v x => lift v fun a => section_visible (B a) _ (x a)
end

section
/-! Paper I, Proposition 2.6. Finiteness follows from surjectivity. -/
open scoped TensorProduct
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
  {ι : Type*} [Fintype ι] {U W G : ι → Type*}
  [∀ a, AddCommGroup (U a)] [∀ a, AddCommGroup (W a)]
  [∀ a, Module R (U a)] [∀ a, Module R (W a)]
  [∀ a, Module.Finite R (U a)] [∀ a, Module.Finite R (W a)]
  [∀ a, Module.Free R (U a)] [∀ a, Module.Free R (W a)]
  [∀ a, AddCommGroup (G a)] [∀ a, Module (ResidueField R) (G a)]
  (F : (a : ι) → U a →ₗ[R] W a)

/-- No finiteness hypothesis on the obstruction spaces is needed.
It follows from the joint surjection over a regular local ring. -/
theorem blocks_of_finite_tangent (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
    (L : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R] ((a : ι) → G a))
    (onto : Function.Surjective L)
    (h₀ : ∀ a, finrank (ResidueField R) (LinearMap.ker (special (F a))) = 1)
    (h₁ : ∀ a, finrank (ResidueField R) (HOne F a) = finrank (ResidueField R) (G a))
    (lift : ∀ v, (∀ a, visible (F a) (tangentMap s hs v)) → ∀ a, L v a = 0) :
    SectionBlocks F (fun a => finrank (ResidueField R) (G a)) := by
  have fin (a : ι) : FiniteDimensional (ResidueField R) (G a) :=
    Module.Finite.of_surjective ((LinearMap.proj a).comp L)
      ((Function.surjective_eval a).comp onto)
  exact blocks_of_visible F s hs L onto h₀ h₁ lift
end

end
end EPI.Incidence.NormalDirections.Nested
