import EPIPaperICommonSymmetricOpennessOnLine

/-! Polynomial continuation of a generating pair in a moving kernel with complementary injectivity -/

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

variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]
open Module


section
/-! Cramer's rule along the affine line with the identity at the distinguished parameter -/
theorem cramer_line {n : ℕ} (R : Matrix (Fin n) (Fin n) K) :
    ∃ p : K[X], p.eval 0 = 1 ∧
      ∀ v : Fin n → K, ∃ u : Fin n → K[X], ∀ t : K,
        let z := fun i => (u i).eval t
        z + t • R.mulVec z = p.eval t • v := by
  let A : Matrix (Fin n) (Fin n) K[X] :=
    1 + (Polynomial.X : K[X]) • R.map (Polynomial.C : K →+* K[X])
  have eval (t : K) : A.map (Polynomial.evalRingHom t) = 1 + t • R := by
    ext i j
    simp [A,Matrix.one_apply,apply_ite]
    exact mul_comm _ _
  refine ⟨A.det,?_,?_⟩
  · change Polynomial.evalRingHom (0 : K) A.det = 1
    rw [RingHom.map_det]
    change (A.map (Polynomial.evalRingHom (0 : K))).det = 1
    rw [eval,zero_smul,add_zero,Matrix.det_one]
  intro v
  let b : Fin n → K[X] := fun i => Polynomial.C (v i)
  refine ⟨A.cramer b,?_⟩
  intro t z
  have e : (Polynomial.evalRingHom t) ∘ (A.mulVec (A.cramer b)) =
      (A.map (Polynomial.evalRingHom t)).mulVec z :=
    funext fun i => (Polynomial.evalRingHom t).map_mulVec A (A.cramer b) i
  rw [Matrix.mulVec_cramer,eval,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec] at e
  rw [← e]
  ext i
  simp [b,Polynomial.eval_mul]
end

section
/-! Linear images and normalized corrections of polynomial paths -/
theorem polyPath.map {f : K → A} (h : polyPath f) (l : A →ₗ[K] B) :
    polyPath fun t => l (f t) := by
  obtain ⟨n,b,p,h⟩ := h
  refine ⟨n,fun i => l (b i),p,fun t => ?_⟩
  dsimp only
  rw [h t,map_sum]
  exact Finset.sum_congr rfl fun i _ => l.map_smul _ _

theorem polyPath.correct {f : K → A} (h : polyPath f) (p : K[X]) (v : A) :
    polyPath fun t => p.eval t • v - t • f t := by
  obtain ⟨n,b,u,h⟩ := h
  refine ⟨n+1,Fin.cons v b,Fin.cons p (fun i => -(Polynomial.X * u i)),fun t => ?_⟩
  dsimp only
  rw [h t,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_zero,sub_eq_add_neg]
  congr 1
  rw [Finset.smul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.cons_succ,Fin.cons_succ,Polynomial.eval_neg,Polynomial.eval_mul,Polynomial.eval_X,
    neg_smul,mul_smul]
end

section
/-! A single normalized denominator works for every right hand side -/
theorem cramer_endo [Module.Finite K A] (R : A →ₗ[K] A) :
    ∃ p : K[X], p.eval 0 = 1 ∧
      ∀ v : A, ∃ f : K → A, polyPath f ∧
        ∀ t, f t + t • R (f t) = p.eval t • v := by
  let b := finBasis K A
  obtain ⟨p,a,h⟩ := cramer_line (LinearMap.toMatrix b b R)
  refine ⟨p,a,?_⟩
  intro v
  obtain ⟨u,z⟩ := h (b.equivFun v)
  let f := fun t => b.equivFun.symm (fun i => (u i).eval t)
  refine ⟨f,⟨_,b,u,fun _ => b.equivFun_symm_apply _⟩,?_⟩
  intro t
  apply b.equivFun.injective
  have k : b.equivFun (R (f t)) =
      (LinearMap.toMatrix b b R).mulVec (b.equivFun (f t)) :=
    (LinearMap.toMatrix_mulVec_repr b b R (f t)).symm
  rw [map_add,b.equivFun.map_smul,k,b.equivFun.map_smul]
  have c : b.equivFun (f t) = fun i => (u i).eval t := b.equivFun.apply_symm_apply _
  rw [c]
  exact z t
end

section
/-! Lift any special kernel vector and retain injectivity on a fixed complement -/
theorem deform_kernel [Module.Finite K C] (L R : A →ₗ[K] C) (j : B →ₗ[K] A)
    (e : Function.Bijective (L.comp j)) (v : A) (h : L v = 0) :
    ∃ f : K → A, polyPath f ∧ f 0 = v ∧
      (∀ t, (L + t • R) (f t) = 0) ∧
      ∀ᶠ t : K in cofinite, Function.Injective ((L + t • R).comp j) := by
  let b := LinearEquiv.ofBijective (L.comp j) e
  let a := j.comp b.symm.toLinearMap
  have inv (x : C) : L (a x) = x := b.apply_symm_apply x
  let U := R.comp a
  obtain ⟨p,d,r⟩ := cramer_endo U
  obtain ⟨z,g,k⟩ := r (R v)
  refine ⟨fun t => p.eval t • v - t • a (z t),(g.map a).correct p v,?_,?_,?_⟩
  · dsimp only
    rw [d,one_smul,zero_smul,sub_zero]
  · intro t
    have eq : z t + t • R (a (z t)) = p.eval t • R v := k t
    rw [LinearMap.add_apply,LinearMap.smul_apply,map_sub,map_sub,L.map_smul,
      L.map_smul,R.map_smul,R.map_smul,h,smul_zero,inv,← eq,add_sub_cancel_right,
      zero_sub,neg_add_cancel]
  have ne : p ≠ 0 := fun x => zero_ne_one ((congrArg (Polynomial.eval 0) x.symm).trans d)
  have ok : ∀ᶠ t : K in cofinite, p.eval t ≠ 0 := by
    exact (Polynomial.finite_setOfPred_isRoot ne).subset fun t n => not_not.mp n
  filter_upwards [ok] with t ht
  have sur : Function.Surjective (LinearMap.id + t • U : C →ₗ[K] C) := by
    intro y
    obtain ⟨w,_,a₁⟩ := r ((p.eval t)⁻¹ • y)
    exact ⟨w t,(a₁ t).trans (smul_inv_smul₀ ht _)⟩
  have id (w : B) : (LinearMap.id + t • U : C →ₗ[K] C) (b w) =
      ((L + t • R).comp j) w := by
    change b w + t • R (j (b.symm (b w))) = _
    rw [b.symm_apply_apply]
    rfl
  intro x y e'
  exact b.injective ((LinearMap.injective_iff_surjective.mpr sur)
    ((id x).trans (e'.trans (id y).symm)))
end

section
/-! A matching condition and the existence of a pair without a common zero persist along affine lines -/
variable [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
  (L N : InvertibleSheaf X)

theorem cover_in_kernel [Module.Finite K C] (a b : A →ₗ[K] C) (j : B →ₗ[K] A)
    (l : A →ₗ[K] Γ(L.obj,⊤)) (r : A →ₗ[K] Γ(N.obj,⊤))
    (e : Function.Bijective (a.comp j)) (v : A) (h : a v = 0)
    (g : ∀ x : X, x ∈ L.obj.nonvanishingLocus (l v) ∨ x ∈ N.obj.nonvanishingLocus (r v)) :
    ∀ᶠ t : K in cofinite,
      Function.Injective ((a + t • b).comp j) ∧
      ∃ z : A, (a + t • b) z = 0 ∧ ∀ x : X,
        x ∈ L.obj.nonvanishingLocus (l z) ∨ x ∈ N.obj.nonvanishingLocus (r z) := by
  obtain ⟨f,u,s,h₁,h₂⟩ := deform_kernel a b j e v h
  have p := cover_on_line L N (fun t => l (f t)) (fun t => r (f t))
    (u.map l) (u.map r) (a:=(0:K)) (by simp only [s]; exact g)
  filter_upwards [h₂,p] with t d c
  exact ⟨d,f t,h₁ t,c⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
