import EPINativeGenericMovingMember
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! Independent parameter coefficients cannot cancel a nonzero
member of a prescribed family of vectors. The same actual statement
on global sections after native flat base change is the ingredient
ensuring that a generic moving divisor does not contain an original
boundary component when some member avoids it. -/
namespace EPI.NativeGenericRestrictionNonzero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {n : ℕ}
local notation "P" => MvPolynomial (Fin n) k
local notation "L" => FractionRing P

def genericRate (i : Fin n) : L :=
  algebraMap P L (MvPolynomial.X i)

/-- The actual independent generic tensor is nonzero whenever
at least one of the original vectors is nonzero. -/
theorem actual_native_generic_tensor_nonzero
    {V : Type v} [AddCommGroup V] [Module k V]
    (s₀ : V) (s : Fin n → V) (h : s₀ ≠ 0 ∨ ∃ i, s i ≠ 0) :
    ((1 : L) ⊗ₜ[k] s₀ + ∑ i, genericRate (k:=k) i ⊗ₜ[k] s i) ≠ 0 := by
  classical
  obtain ⟨φ,hφ⟩ : ∃ φ : Module.Dual k V, φ s₀ ≠ 0 ∨ ∃ i, φ (s i) ≠ 0 := by
    rcases h with h₀ | ⟨i,hi⟩
    · obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k h₀
      exact ⟨φ,Or.inl hφ⟩
    · obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k hi
      exact ⟨φ,Or.inr ⟨i,hφ⟩⟩
  let T : L ⊗[k] V →ₗ[k] L :=
    (TensorProduct.rid k L).toLinearMap.comp
      (TensorProduct.map (LinearMap.id : L →ₗ[k] L) φ)
  have hT (a : L) (v : V) : T (a ⊗ₜ[k] v) = φ v • a := by
    simp [T]
  let F := EPI.NativeGenericMovingMember.affineMember (φ s₀) (fun i => φ (s i))
  have hc (i : Fin n) : φ (s i) • genericRate (k:=k) i =
      algebraMap P L (MvPolynomial.monomial (Finsupp.single i 1) (φ (s i))) := by
    rw [Algebra.smul_def,genericRate,IsScalarTower.algebraMap_apply k P L]
    change algebraMap P L (MvPolynomial.C (φ (s i))) * algebraMap P L (MvPolynomial.X i) = _
    rw [← map_mul,MvPolynomial.C_mul_X_eq_monomial]
  have h₀ : φ s₀ • (1 : L) = algebraMap P L (MvPolynomial.C (φ s₀)) := by
    calc
      _ = algebraMap k L (φ s₀) := by rw [Algebra.smul_def,mul_one]
      _ = _ := IsScalarTower.algebraMap_apply k P L _
  have hEval : T ((1 : L) ⊗ₜ[k] s₀ + ∑ i, genericRate (k:=k) i ⊗ₜ[k] s i) =
      algebraMap P L F := by
    rw [map_add,map_sum,hT,h₀]
    change _ = algebraMap P L
      (MvPolynomial.C (φ s₀) + ∑ i, MvPolynomial.monomial (Finsupp.single i 1) (φ (s i)))
    rw [map_add,map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hT _ _).trans (hc i)
  intro hz
  have hF : F = 0 := (map_eq_zero_iff _ (IsFractionRing.injective P L)).mp
    (hEval.symm.trans ((congrArg T hz).trans (map_zero T)))
  rcases hφ with hφ₀ | ⟨i,hi⟩
  · apply hφ₀
    have he : F.coeff 0 = 0 := by rw [hF]; simp
    exact (EPI.NativeGenericMovingMember.affineMember_coeff_zero _ _).symm.trans he
  · apply hi
    have he : F.coeff (Finsupp.single i 1) = 0 := by rw [hF]; simp
    exact (EPI.NativeGenericMovingMember.affineMember_coeff_single _ _ i).symm.trans he

/-- On the actual scalar pullback of a quasi-coherent sheaf, the
generic combination of its actual pulled sections is nonzero.
This applies to the native restriction of a line to a prescribed
proper prime component. -/
theorem actual_native_generic_pulled_sections_nonzero
    {Z Z' : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
    [Z'.Over (Spec (CommRingCat.of L))] [CompactSpace Z] [QuasiSeparatedSpace Z]
    (g : Z' ⟶ Z)
    (H : IsPullback g (Z' ↘ Spec (CommRingCat.of L))
      (Z ↘ Spec (CommRingCat.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (M : Z.Modules) [M.IsQuasicoherent]
    (s₀ : Γ(M,⊤)) (s : Fin n → Γ(M,⊤))
    (h : s₀ ≠ 0 ∨ ∃ i, s i ≠ 0) :
    let pb (t : Γ(M,⊤)) : Γ((Scheme.Modules.pullback g).obj M,⊤) := g.pullbackSections M ⊤ t
    pb s₀ + ∑ i, genericRate (k:=k) i • pb (s i) ≠ 0 := by
  classical
  intro pb
  let e := globalSectionsBaseChangeLinearEquiv H M (bijective_cohomologyBaseChange H M 0)
  have he₀ : e ((1 : L) ⊗ₜ[k] s₀) = pb s₀ :=
    globalSectionsBaseChangeLinearEquiv_one_tmul H M _ _
  have heI (i : Fin n) : e (genericRate (k:=k) i ⊗ₜ[k] s i) =
      genericRate (k:=k) i • pb (s i) := globalSectionsBaseChangeLinearEquiv_tmul H M _ _ _
  have he : e ((1 : L) ⊗ₜ[k] s₀ + ∑ i, genericRate (k:=k) i ⊗ₜ[k] s i) =
      pb s₀ + ∑ i, genericRate (k:=k) i • pb (s i) := by
    rw [map_add,map_sum]
    exact (congrArg (fun a => a + ∑ i, e (genericRate (k:=k) i ⊗ₜ[k] s i)) he₀).trans
      (congrArg (pb s₀ + ·) (Finset.sum_congr rfl fun i _ => heI i))
  intro hz
  apply actual_native_generic_tensor_nonzero (k:=k) (V:=Γ(M,⊤)) s₀ s h
  apply e.injective
  exact he.trans (hz.trans (map_zero e).symm)

end
end EPI.NativeGenericRestrictionNonzero
