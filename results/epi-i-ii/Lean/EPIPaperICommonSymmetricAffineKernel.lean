import EPIPaperICommonSymmetricAffinePolynomialCover
import EPIPaperICommonSymmetricDeformingPairs

/-! Multivariate Cramer continuation on a principal open with complementary injectivity -/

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

variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]
open Module


section
/-! Polynomial functions tested by arbitrary linear functionals -/
namespace AffineParameters

def scalar (f : (σ → K) → K) : Prop :=
  ∃ p : MvPolynomial σ K, ∀ t, MvPolynomial.eval t p = f t

theorem scalar.const (c : K) : scalar (σ:=σ) (fun _ => c) :=
  ⟨MvPolynomial.C c,fun _ => MvPolynomial.eval_C c⟩

theorem scalar.add {f g : (σ → K) → K} (u : scalar f) (v : scalar g) :
    scalar fun t => f t + g t := by
  obtain ⟨p,x⟩ := u
  obtain ⟨q,y⟩ := v
  exact ⟨p+q,fun t => by rw [map_add,x,y]⟩

theorem scalar.variable_shift (i : σ) (a b : K) :
    scalar fun t : σ → K => (t i - a) * b := by
  refine ⟨(MvPolynomial.X i - MvPolynomial.C a) * MvPolynomial.C b,fun t => ?_⟩
  rw [map_mul,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,MvPolynomial.eval_C]

theorem polynomial.map {f : (σ → K) → A} (h : polynomial f) (l : A →ₗ[K] B) :
    polynomial fun t => l (f t) := by
  obtain ⟨n,b,p,h⟩ := h
  refine ⟨n,fun i => l (b i),p,fun t => ?_⟩
  dsimp only
  rw [h t,map_sum]
  exact Finset.sum_congr rfl fun i _ => l.map_smul _ _

theorem polynomial.correct {f : (σ → K) → A} (h : polynomial f)
    (p : MvPolynomial σ K) (v : A) :
    polynomial fun t => MvPolynomial.eval t p • v - f t := by
  obtain ⟨n,b,u,h⟩ := h
  refine ⟨n+1,Fin.cons v b,Fin.cons p (fun i => -u i),fun t => ?_⟩
  dsimp only
  rw [h t,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_zero,sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.cons_succ,Fin.cons_succ,map_neg,neg_smul]

/-- Entrywise polynomial dependence without choices of bases in the statement. -/
def family (L : (σ → K) → A →ₗ[K] C) : Prop :=
  ∀ (x : A) (l : C →ₗ[K] K), scalar (fun t => l (L t x))
end AffineParameters
end

section
/-! One denominator for all polynomial right hand sides of a matrix invertible at a point -/
namespace AffineParameters

theorem cramer {n : ℕ} (a : σ → K) (R : (σ → K) → Matrix (Fin n) (Fin n) K)
    (e : R a = 1) (h : ∀ i j, scalar fun t => R t i j) :
    ∃ p : MvPolynomial σ K, MvPolynomial.eval a p = 1 ∧
      ∀ v : (σ → K) → Fin n → K, (∀ i, scalar fun t => v t i) →
        ∃ u : Fin n → MvPolynomial σ K, ∀ t,
          (R t).mulVec (fun i => MvPolynomial.eval t (u i)) = MvPolynomial.eval t p • v t := by
  unfold scalar at h
  choose c w using h
  let A := Matrix.of c
  have r (t : σ → K) : A.map (MvPolynomial.eval t) = R t := by
    ext i j
    exact w i j t
  refine ⟨A.det,?_,?_⟩
  · rw [RingHom.map_det]
    change (A.map (MvPolynomial.eval a)).det = 1
    rw [r,e,Matrix.det_one]
  intro v y
  unfold scalar at y
  choose b z using y
  refine ⟨A.cramer b,?_⟩
  intro t
  have eq : (MvPolynomial.eval t) ∘ (A.mulVec (A.cramer b)) =
      (A.map (MvPolynomial.eval t)).mulVec (fun i => MvPolynomial.eval t (A.cramer b i)) :=
    funext fun i => (MvPolynomial.eval t).map_mulVec A (A.cramer b) i
  rw [Matrix.mulVec_cramer,r] at eq
  rw [← eq]
  ext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,z]
end AffineParameters
end

section
/-! Polynomial solution up to the determinant on any finite dimensional vector space -/
namespace AffineParameters

theorem normalized [Module.Finite K C] (a : σ → K) (R : (σ → K) → C →ₗ[K] C)
    (e : R a = LinearMap.id) (h : family R) :
    ∃ p : MvPolynomial σ K, MvPolynomial.eval a p = 1 ∧
      ∀ v : (σ → K) → C, (∀ l : C →ₗ[K] K, scalar fun t => l (v t)) →
        ∃ f : (σ → K) → C, polynomial f ∧
          ∀ t, R t (f t) = MvPolynomial.eval t p • v t := by
  let b := finBasis K C
  let L := fun t => LinearMap.toMatrix b b (R t)
  have m : L a = 1 := by simp [L,e]
  let w := fun i => (LinearMap.proj i).comp b.equivFun.toLinearMap
  have y : ∀ i j, scalar (fun t => L t i j) := by
    intro i j
    simp only [L,LinearMap.toMatrix_apply]
    exact h (b j) (w i)
  obtain ⟨p,k,d⟩ := cramer a L m y
  refine ⟨p,k,?_⟩
  intro v j
  obtain ⟨u,z⟩ := d (fun t => b.equivFun (v t)) (fun i => j (w i))
  let f := fun t => b.equivFun.symm (fun i => MvPolynomial.eval t (u i))
  refine ⟨f,⟨_,b,u,fun _ => b.equivFun_symm_apply _⟩,?_⟩
  intro t
  apply b.equivFun.injective
  have r : b.equivFun (R t (f t)) = (L t).mulVec (b.equivFun (f t)) :=
    (LinearMap.toMatrix_mulVec_repr b b (R t) (f t)).symm
  have g : b.equivFun (f t) = fun i => MvPolynomial.eval t (u i) :=
    b.equivFun.apply_symm_apply _
  rw [b.equivFun.map_smul,r,g]
  exact z t
end AffineParameters
end

section
/-! Polynomial continuation of every kernel vector on a neighbourhood with a fixed complement -/
namespace AffineParameters

theorem deform [Module.Finite K C] (a : σ → K) (L : (σ → K) → A →ₗ[K] C)
    (h : family L) (j : B →ₗ[K] A) (e : Function.Bijective ((L a).comp j))
    (v : A) (hv : L a v = 0) :
    ∃ f : (σ → K) → A, polynomial f ∧ f a = v ∧
      (∀ t, L t (f t) = 0) ∧
      ∀ᶠ t in around a, Function.Injective ((L t).comp j) := by
  let b := LinearEquiv.ofBijective ((L a).comp j) e
  let w := j.comp b.symm.toLinearMap
  let R := fun t => (L t).comp w
  have u : R a = LinearMap.id := LinearMap.ext fun x => b.apply_symm_apply x
  obtain ⟨p,d,r⟩ := normalized a R u (fun x l => h (w x) l)
  obtain ⟨z,g,k⟩ := r (fun t => L t v) (h v)
  have z₀ := k a
  rw [u,LinearMap.id_apply,hv,smul_zero] at z₀
  refine ⟨fun t => MvPolynomial.eval t p • v - w (z t),(g.map w).correct p v,?_,?_,?_⟩
  · dsimp only
    rw [d,one_smul,z₀,map_zero,sub_zero]
  · intro t
    rw [map_sub,(L t).map_smul,sub_eq_zero]
    exact (k t).symm
  apply principal.mpr
  refine ⟨p,by rw [d];exact one_ne_zero,?_⟩
  intro t ht
  have sur : Function.Surjective (R t) := by
    intro y
    obtain ⟨f,_,l⟩ := r (fun _ => (MvPolynomial.eval t p)⁻¹ • y) (fun _ => scalar.const _)
    exact ⟨f t,(l t).trans (smul_inv_smul₀ ht _)⟩
  have id (x : B) : R t (b x) = ((L t).comp j) x := by
    change L t (j (b.symm (b x))) = _
    rw [b.symm_apply_apply]
    rfl
  intro x y q
  exact b.injective ((LinearMap.injective_iff_surjective.mpr sur)
    ((id x).trans (q.trans (id y).symm)))
end AffineParameters
end

section
/-! Simultaneous openness of the observation test and the existence of a pair without common zeros -/
namespace AffineParameters

variable [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
  (L N : InvertibleSheaf X)

theorem observed [Module.Finite K A] [Module.Finite K B] [Module.Finite K C]
    (a : σ → K) (f : (σ → K) → A →ₗ[K] C) (hf : family f) (j : A →ₗ[K] B)
    (l : A →ₗ[K] Γ(L.obj,⊤)) (r : A →ₗ[K] Γ(N.obj,⊤))
    (d : finrank K C + finrank K B ≤ finrank K A)
    (i : ∀ x : A, f a x = 0 → j x = 0 → x = 0)
    (v : A) (h : f a v = 0)
    (g : ∀ x : X, x ∈ L.obj.nonvanishingLocus (l v) ∨ x ∈ N.obj.nonvanishingLocus (r v)) :
    ∀ᶠ t in around a, (∀ x : A, f t x = 0 → j x = 0 → x = 0) ∧
      ∃ z : A, f t z = 0 ∧ ∀ x : X,
        x ∈ L.obj.nonvanishingLocus (l z) ∨ x ∈ N.obj.nonvanishingLocus (r z) := by
  obtain ⟨w,u,c,s,m⟩ := deform a f hf (LinearMap.ker j).subtype (iso_on_kernel (f a) j d i) v h
  have y := cover L N _ _ (u.map l) (u.map r) (a:=a) (by rw [c]; exact g)
  filter_upwards [m,y] with t j₁ j₂
  refine ⟨?_,w t,s t,j₂⟩
  intro x e k
  let z : LinearMap.ker j := ⟨x,k⟩
  have eq : z = 0 := (injective_iff_map_eq_zero _).mp j₁ z e
  exact congrArg Subtype.val eq
end AffineParameters
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
