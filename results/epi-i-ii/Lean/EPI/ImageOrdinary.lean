import EPI.ImageTaylor

/-! The actual quadratic term is a product of independent covectors on the projective tangent space. The singularities are ordinary nodes. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

/-- The tangent cone on the projective tangent space. The two independent
forms vanish in the radial direction, and their product gives exactly the
quadratic coefficient of the restriction of F to every line. -/
structure TangentCone (F : H 3 K) (P : Fin 3 → K)
    (A B : (Fin 3 → K) →ₗ[K] K) : Prop where
  zero : eval P F = 0
  singular : ∀ i, eval P (pderiv i F) = 0
  radialA : A P = 0
  radialB : B P = 0
  independent : Function.Surjective (A.prod B)
  quadratic : ∃ r : K, r ≠ 0 ∧ ∀ u, (onRay P u F).coeff 2 = r * (A u * B u)

def Ordinary (F : H 3 K) (P : Fin 3 → K) :=
  P ≠ 0 ∧ ∃ A B, TangentCone F P A B

theorem TangentCone.exact_order {A B : (Fin 3 → K) →ₗ[K] K} (q : TangentCone F P A B) :
    (∀ u, (onRay P u F).coeff 0 = 0 ∧ (onRay P u F).coeff 1 = 0) ∧
      ∃ u, (onRay P u F).coeff 2 ≠ 0 := by
  obtain ⟨r,h,t⟩ := q.quadratic
  obtain ⟨u,e⟩ := q.independent (1,1)
  exact ⟨fun v => by rw [(taylor P v F).1,(taylor P v F).2.1,q.zero,
    diff_zero q.singular,LinearMap.zero_apply];exact ⟨rfl,rfl⟩,
    u,by rw [t,show A u = 1 from congrArg Prod.fst e,
      show B u = 1 from congrArg Prod.snd e,mul_one,mul_one];exact h⟩

variable [CharZero K]

theorem Equation.tangent_cone (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) (n : Node) :
    ∃ A B, TangentCone F (mark x n) A B ∧
      A (velocity x (n,false)) = 0 ∧ A (velocity x (n,true)) ≠ 0 ∧
      B (velocity x (n,false)) ≠ 0 ∧ B (velocity x (n,true)) = 0 := by
  obtain ⟨f,g,c,k,l,t,r,hf,hg,_⟩ := a.quartics o s n
  have z := mark_zero a n
  have u := mark_partials a o s n
  refine ⟨diff (mark x n) f,diff (mark x n) g,
    ⟨z,u,?_,?_,r.independent,?_⟩,r.fU,r.fV,r.gU,r.gV⟩
  · rw [diff_euler hf,r.vanF,mul_zero]
  · rw [diff_euler hg,r.vanG,mul_zero]
  obtain ⟨b,d,e⟩ := r.split z (diff_zero u)
  refine ⟨b,d,fun v => ?_⟩
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  rw [(taylor _ _ F).2.2,e]
  ring

theorem TangentCone.scale {A B : (Fin 3 → K) →ₗ[K] K} (q : TangentCone F P A B)
    (a : F.IsHomogeneous 6) {c : K} (l : c ≠ 0) : TangentCone F (c • P) A B := by
  refine ⟨by rw [a.eval_smul,q.zero,mul_zero],
    fun j => by rw [a.pderiv.eval_smul,q.singular,mul_zero],
    by rw [map_smul,q.radialA,smul_zero],by rw [map_smul,q.radialB,smul_zero],
    q.independent,?_⟩
  obtain ⟨r,h,t⟩ := q.quadratic
  refine ⟨c^4*r,mul_ne_zero (pow_ne_zero _ l) h,fun u => ?_⟩
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  rw [(taylor _ _ F).2.2,polar_scale _ _ _ a,← (taylor _ _ F).2.2,t]
  norm_num
  ring

theorem Equation.ordinary_iff (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) (e : P ≠ 0) : Ordinary F P ↔ OnMark x P := by
  constructor
  · rintro ⟨_,A,B,q⟩
    exact (a.singular_iff o s).mp ⟨q.zero,q.singular⟩
  rintro ⟨n,b⟩
  obtain ⟨c,v⟩ := b.scale (mark_ne o s n)
  have w : c ≠ 0 := by intro h;rw [h,zero_smul] at v;exact e v
  obtain ⟨A,B,q,_⟩ := a.tangent_cone o s n
  exact ⟨e,A,B,v.symm ▸ q.scale a.degree w⟩

end
end EPI.Incidence.Image
