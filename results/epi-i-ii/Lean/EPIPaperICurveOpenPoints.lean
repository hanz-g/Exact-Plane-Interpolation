import EPIPaperICurveDerivation
import BiranIINativeAffineRationalTensorDomain

/-! A nonzero function on the prime plane curve detects rational points. A single transverse equation can avoid an arbitrary finite list of fibres. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

open MvPolynomial EPI.Incidence.Coble
variable {f s g : Forms K}
    {ρ : Coord f →ₐ[K] PowerSeries K} {Q : Fin 2 → K}

theorem coord_domain (h : Prime f) : IsDomain (Coord f) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime h.ne_zero).mpr h)

theorem rational_point [IsAlgClosed K] (h : Prime f) (b : res f g ≠ 0) :
    ∃ q : Fin 2 → K, eval q f = 0 ∧ eval q g ≠ 0 := by
  have := coord_domain h
  obtain ⟨π,d⟩ := BiranII.NativeAffineRationalTensorDomain.actual_affine_rational_point_detects_nonzero
    K (Coord f) (res f g) b
  let φ := π.comp (res f)
  let q := φ ∘ MvPolynomial.X
  have e (r : Forms K) : eval q r = π (res f r) := by
    change eval q r = φ r
    conv_rhs => rw [aeval_unique φ]
    rfl
  exact ⟨q,by rw [e,res_zero.mpr (dvd_refl f),map_zero],by rwa [e]⟩

theorem exists_point_ne [IsAlgClosed K] (h : Prime f)
    (b : res f g ≠ 0) (c : res f (jac f s) ≠ 0) (T : Finset K) :
    ∃ q : Fin 2 → K, eval q f = 0 ∧ eval q g ≠ 0 ∧ eval q s ∉ T := by
  have := coord_domain h
  have u (z : K) : res f (s - MvPolynomial.C z) ≠ 0 := by
    intro v
    have w := congrArg (tangentMap f) v
    apply c
    simpa only [tangent_res,map_zero,jac_apply,map_sub,pderiv_C,mul_zero,sub_self,sub_zero] using w
  have n : res f (g * ∏ z ∈ T, (s-MvPolynomial.C z)) ≠ 0 := by
    rw [map_mul,map_prod]
    exact mul_ne_zero b (Finset.prod_ne_zero_iff.mpr fun z _ => u z)
  obtain ⟨q,a,y⟩ := rational_point h n
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at y
  refine ⟨q,a,y.1,?_⟩
  intro m
  apply y.2 _ m
  rw [map_sub,eval_C,sub_self]

end
end EPI.MovingZero
