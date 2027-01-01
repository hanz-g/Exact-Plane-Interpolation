import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
/-! Dense rational points on the actual affine integral chart over an
algebraically closed field, and integrality of its tensor product with
another integral chart. The tensor proof uses actual scalar maps
detecting two nonzero basis coefficients at one rational point. -/
namespace BiranII.NativeAffineRationalTensorDomain
open MvPolynomial TensorProduct
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u
theorem actual_affine_rational_point_detects_nonzero
    (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) (ha : a ≠ 0) :
    ∃ q : A →ₐ[k] k, q a ≠ 0 := by
  obtain ⟨n,f,hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k) (S := A)).mp inferInstance
  obtain ⟨z,hz⟩ := hf a
  let I := RingHom.ker f.toRingHom
  have hPrime : I.IsPrime := RingHom.ker_isPrime f.toRingHom
  have hzI : z ∉ I := fun h => ha (hz.symm.trans h)
  have hV : z ∉ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k),hPrime.radical]
    exact hzI
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hV
  push Not at hV
  obtain ⟨x,hx,hxz⟩ := hV
  have hK : RingHom.ker f.toRingHom ≤ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom :=
    fun p hp => (MvPolynomial.mem_zeroLocus_iff.mp hx) p hp
  let q : A →ₐ[k] k := AlgHom.liftOfSurjective f hf (MvPolynomial.aeval x) hK
  refine ⟨q,?_⟩
  rw [← hz,show q (f z) = (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] k) z from
    AlgHom.liftOfSurjective_apply f hf (MvPolynomial.aeval x) hK z]
  exact hxz

theorem actual_affine_tensor_domain_of_rational_separation
    (k A B : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B]
    (hA : ∀ a : A, a ≠ 0 → ∃ q : A →ₐ[k] k, q a ≠ 0) :
    IsDomain (A ⊗[k] B) := by
  classical
  let b := Module.Basis.ofVectorSpace k B
  let c := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  let ev (q : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] B :=
    (Algebra.TensorProduct.lid k B).toAlgHom.comp (Algebra.TensorProduct.map q (AlgHom.id k B))
  have hCoeff (q : A →ₐ[k] k) (t : A ⊗[k] B) (j : Module.Basis.ofVectorSpaceIndex k B) :
      b.repr (ev q t) j = q (c t j) := by
    refine TensorProduct.inductionOn t ?_ ?_
    · intro x y
      change b.repr (ev q (x ⊗ₜ[k] y)) j = q ((TensorProduct.equivFinsuppOfBasisRight (M := A) b) (x ⊗ₜ[k] y) j)
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
      have hE : ev q (x ⊗ₜ[k] y) = q x • y := by
        simp [ev]
      rw [hE,map_smul,Finsupp.smul_apply]
      calc
        q x • (b.repr y) j = (b.repr y) j • q x := by
          simp only [smul_eq_mul,mul_comm]
        _ = q ((b.repr y) j • x) := by
          calc
            (b.repr y) j • q x = algebraMap k k ((b.repr y) j) * q x :=
              Algebra.smul_def _ _
            _ = q (algebraMap k A ((b.repr y) j)) * q x :=
              congrArg (fun z : k => z * q x) (q.commutes _).symm
            _ = q (algebraMap k A ((b.repr y) j) * x) := (map_mul q _ _).symm
            _ = q ((b.repr y) j • x) :=
              congrArg (fun z : A => q z) (Algebra.smul_def _ _).symm
    · intro t₁ t₂ h₁ h₂
      simp only [map_add,Finsupp.add_apply,h₁,h₂]
  have hNZ (t : A ⊗[k] B) (ht : t ≠ 0) : ∃ j, c t j ≠ 0 := by
    by_contra h
    push Not at h
    apply ht
    apply c.injective
    rw [map_zero]
    ext j
    exact h j
  obtain ⟨q₀,_hq₀⟩ := hA 1 one_ne_zero
  apply (isDomain_iff_noZeroDivisors_and_nontrivial (A ⊗[k] B)).mpr
  refine ⟨⟨?_⟩,(ev q₀).toRingHom.domain_nontrivial⟩
  intro t₁ t₂ h
  by_cases h₁ : t₁ = 0
  · exact Or.inl h₁
  by_cases h₂ : t₂ = 0
  · exact Or.inr h₂
  obtain ⟨i,hi⟩ := hNZ t₁ h₁
  obtain ⟨j,hj⟩ := hNZ t₂ h₂
  obtain ⟨q,hq⟩ := hA (c t₁ i * c t₂ j) (mul_ne_zero hi hj)
  have hqi : q (c t₁ i) ≠ 0 := fun hz => hq (by rw [map_mul,hz,zero_mul])
  have hqj : q (c t₂ j) ≠ 0 := fun hz => hq (by rw [map_mul,hz,mul_zero])
  have he₁ : ev q t₁ ≠ 0 := fun hz => hqi (by rw [← hCoeff,hz,map_zero,Finsupp.zero_apply])
  have he₂ : ev q t₂ ≠ 0 := fun hz => hqj (by rw [← hCoeff,hz,map_zero,Finsupp.zero_apply])
  exact False.elim ((mul_ne_zero he₁ he₂) (by rw [← map_mul,h,map_zero]))
end
end BiranII.NativeAffineRationalTensorDomain
