import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ModuleCat.Minimal.Retract
import TauCeti.Algebra.Homology.ModuleCat.BaseChange
import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity

/-! I 2.6. A minimal complex yields the two desired comparisons without truncation. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open CategoryTheory IsLocalRing Module
open scoped TensorProduct
universe u
variable {R : Type u} [CommRing R]

section
/-! Paper I, Proposition 2.6. Only the adjacent differentials are needed. -/
variable (P : CochainComplex (ModuleCat.{u} R) ℤ) (S : Type u) [CommRing S] [Algebra R S]

/-- The complex used on any test fibre, with its own scalar action. -/
abbrev extended :=
  ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (.up ℤ)).obj P

/-- In degree zero there are no boundaries, even on a non-flat base change. -/
def zeroComplexKernel [P.IsStrictlyGE 0] :
    (extended P S).homology 0 ≃ₗ[S] LinearMap.ker ((P.d 0 1).hom.baseChange S) := by
  refine (P.homologyExtendScalarsLinearEquiv S (i := -1) (j := 0) (k := 1)
    ((ComplexShape.up ℤ).prev_eq' (show (-1 : ℤ) + 1 = 0 by decide))
    ((ComplexShape.up ℤ).next_eq' rfl)) ≪≫ₗ ?_
  refine (Submodule.equivMapOfInjective (LinearMap.range ((P.d (-1) 0).hom.baseChange S)).mkQ ?_ _).symm
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.ker_mkQ, LinearMap.range_eq_bot]
  have z : P.d (-1) 0 = 0 := (P.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src _ _
  simp [z]

/-- In degree one only the following differential has to vanish after
specialization. Later terms of the complex may be arbitrary. -/
def oneComplexCokernel (h : (P.d 1 2).hom.baseChange S = 0) :
    (extended P S).homology 1 ≃ₗ[S]
      (S ⊗[R] P.X 1) ⧸ LinearMap.range ((P.d 0 1).hom.baseChange S) := by
  refine (P.homologyExtendScalarsLinearEquiv S (i := 0) (j := 1) (k := 2)
    ((ComplexShape.up ℤ).prev_eq' rfl) ((ComplexShape.up ℤ).next_eq' rfl)) ≪≫ₗ ?_
  rw [h, LinearMap.ker_zero, Submodule.map_top, Submodule.range_mkQ]
  exact Submodule.topEquiv
end

section
/-! Paper I, Proposition 2.6. Minimality and the obstruction cokernel. -/
variable [IsLocalRing R] (P : CochainComplex (ModuleCat.{u} R) ℤ)

/-- Tensoring a minimal differential with the residue field kills it. -/
theorem minimal_special (h : P.IsMinimal) (i j : ℤ) :
    (P.d i j).hom.baseChange (ResidueField R) = 0 := by
  have a := HomologicalComplex.isMinimal_iff_range_le_maximalIdeal_smul.mp h i j
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul,LinearMap.zero_apply]
    refine Submodule.smul_induction_on (a (LinearMap.mem_range_self _ x)) ?_ ?_
    · intro t ht y _
      rw [← TensorProduct.smul_tmul,Algebra.smul_def]
      change (residue R t * r) ⊗ₜ[R] y = _
      rw [(residue_eq_zero_iff _).mpr ht,zero_mul,TensorProduct.zero_tmul]
    · intro x y hx hy
      rw [TensorProduct.tmul_add,hx,hy,zero_add]

/-- A minimal complex gives H¹ by a single cokernel
without the additional hypothesis of fibre acyclicity in degrees ≥ 2. -/
def minimalCokernel (h : P.IsMinimal) :
    (extended P (ResidueField R)).homology 1 ≃ₗ[ResidueField R]
      (ResidueField R ⊗[R] P.X 1) ⧸ LinearMap.range
        ((P.d 0 1).hom.baseChange (ResidueField R)) :=
  oneComplexCokernel P _ (minimal_special P h 1 2)
end

section
/-! Paper I, Proposition 2.6. One minimal complex for every base change. -/
variable (P : CochainComplex (ModuleCat.{u} R) ℤ)

/-- Tensor need not be flat. Homotopy equivalences still induce
cohomology comparisons over every base algebra. -/
def homotopyComparison {Q : CochainComplex (ModuleCat.{u} R) ℤ}
    (e : HomotopyEquiv Q P) (S : Type u) [CommRing S] [Algebra R S] (i : ℤ) :
    (extended Q S).homology i ≃ₗ[S] (extended P S).homology i :=
  (((ModuleCat.extendScalars (algebraMap R S)).mapHomotopyEquiv e).toHomologyIso i).toLinearEquiv

/-- Minimize a single perfect complex before making any base changes. -/
theorem minimize [IsLocalRing R] (b : ℤ) [P.IsStrictlyGE 0] [P.IsStrictlyLE b]
    (f : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) :
    ∃ Q : CochainComplex (ModuleCat.{u} R) ℤ, Q.IsStrictlyGE 0 ∧ Q.IsMinimal ∧
      (∀ i, Module.Free R (Q.X i) ∧ Module.Finite R (Q.X i)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] (i : ℤ),
        Nonempty ((extended Q S).homology i ≃ₗ[S] (extended P S).homology i) := by
  have : ∀ i, Module.Finite R (P.X i) := fun i => (f i).1
  have : ∀ i, Module.Projective R (P.X i) := fun i => (f i).2
  obtain ⟨Q,e,h,_,q,_,g⟩ := CochainComplex.exists_isMinimal_homotopyEquiv P 0 b
  exact ⟨Q,q,h,g,fun S _ _ i => ⟨homotopyComparison P e S i⟩⟩
end

end
end EPI.Incidence.NormalDirections.Nested
