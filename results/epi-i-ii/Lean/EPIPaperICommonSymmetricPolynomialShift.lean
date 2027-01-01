import EPIPaperICommonSymmetricPolynomialDetection

/-! Polynomial families of binary shears over arbitrary coefficient algebras -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.Modules IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry Polynomial
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
open Hartogs
attribute [local instance] Hartogs.over openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
open Filter
variable {ι : Type v}
variable {σ : Type}
open scoped Topology

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
variable {R : Type u} [CommRing R] [Algebra K R]

section
/-! Finite expansions are closed under scalar products and sums, even over infinite-dimensional targets -/
namespace AffineParameters

theorem polynomial.constant (x : A) : polynomial fun _ : σ → K => x :=
  ⟨1,fun _ => x,fun _ => 1,fun t => by simp⟩

theorem polynomial.add {f g : (σ → K) → A} (h : polynomial f) (k : polynomial g) :
    polynomial fun t => f t + g t := by
  obtain ⟨m,x,p,h⟩ := h
  obtain ⟨n,y,q,k⟩ := k
  refine ⟨m+n,Fin.append x y,Fin.append p q,fun t => ?_⟩
  simp only [h t,k t,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem polynomial.smul {f : (σ → K) → K} {g : (σ → K) → A}
    (h : scalar f) (k : polynomial g) : polynomial fun t => f t • g t := by
  obtain ⟨p,h⟩ := h
  obtain ⟨n,y,q,k⟩ := k
  refine ⟨n,y,fun i => p * q i,fun t => ?_⟩
  simp only [k t,Finset.smul_sum,map_mul,h t,mul_smul]

theorem polynomial.sum (s : Finset ι) (f : ι → (σ → K) → A)
    (h : ∀ i, polynomial (f i)) : polynomial fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact polynomial.constant 0
  | @insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (h i).add ih
end AffineParameters
end

section
/-! Operations in the coefficient ring and polynomial testing in its dual -/
namespace AffineParameters

theorem polynomial.observe {f : (σ → K) → A} (h : polynomial f) (l : A →ₗ[K] K) :
    scalar fun t => l (f t) := by
  obtain ⟨m,x,p,h⟩ := h
  refine ⟨∑ i, p i * MvPolynomial.C (l (x i)), fun t => ?_⟩
  simp only [h t,map_sum,map_mul,MvPolynomial.eval_C]
  exact Finset.sum_congr rfl fun i _ => (l.map_smul _ _).symm

theorem polynomial.mul {f g : (σ → K) → R} (h : polynomial f) (k : polynomial g) :
    polynomial fun t => f t * g t := by
  obtain ⟨m,x,p,h⟩ := h
  have e : (fun t => f t * g t) =
      fun t => ∑ i, MvPolynomial.eval t (p i) • (x i * g t) := by
    funext t
    simp only [h t,Finset.sum_mul,smul_mul_assoc]
  rw [e]
  exact polynomial.sum Finset.univ _ fun i =>
    polynomial.smul ⟨p i,fun _ => rfl⟩ (k.map (Algebra.lmul K R (x i)))

theorem polynomial.pow {f : (σ → K) → R} (h : polynomial f) (m : ℕ) :
    polynomial fun t => (f t)^m := by
  induction m with
  | zero => simp only [pow_zero]; exact polynomial.constant _
  | succ m ih => simp only [pow_succ]; exact ih.mul h

theorem polynomial.neg {f : (σ → K) → A} (h : polynomial f) :
    polynomial fun t => -f t := by
  simpa only [neg_one_smul] using polynomial.smul (scalar.const (-1 : K)) h
end AffineParameters
end

section
/-! Translation of binary coefficients in a coordinate algebra is a polynomial family -/
namespace AffineParameters

theorem polynomial.components {n : ℕ} {f : (σ → K) → Fin n → A}
    (h : ∀ i, polynomial (fun t => f t i)) : polynomial f := by
  have e : f = fun t => ∑ i : Fin n, LinearMap.single K (fun _ : Fin n => A) i (f t i) := by
    funext t j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Ne.symm ne]
    · simp
  rw [e]
  exact polynomial.sum Finset.univ _ fun i => (h i).map _

variable {m : ℕ}
def shear (z : R) (m : ℕ) : (Fin (m+1) → R) →ₗ[R] (Fin (m+1) → R) where
  toFun := shift 1 z
  map_add' x y := by
    ext
    simp only [shift,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r x := by
    ext
    simp only [shift,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

theorem shift_polynomial {z : (σ → K) → R} (h : polynomial z) (x : Fin (m+1) → R) :
    polynomial fun t => shear (z t) m x := by
  apply polynomial.components
  intro i
  change polynomial (fun t => ∑ j, x j * entry 1 (z t) j.val i.val)
  exact polynomial.sum Finset.univ _ fun j =>
    (polynomial.constant (x j)).mul
      (((polynomial.constant _).mul (h.pow (j.val-i.val))).mul (polynomial.constant _))

theorem shift_family {z : (σ → K) → R} (h : polynomial z) (p : A →ₗ[K] (Fin (m+1) → R)) :
    family fun t => ((shear (z t) m).restrictScalars K).comp p :=
  fun x l => (shift_polynomial h (p x)).observe l
end AffineParameters
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
