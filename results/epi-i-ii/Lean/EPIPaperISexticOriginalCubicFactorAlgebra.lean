import EPIPaperISexticOriginalCubicRemainder

/-! Computations in abstract commutative rings, separated from the
actual native Rees types. The coefficients and the polynomial are
precisely those in the original Y₀ Taylor formula. -/
noncomputable section
namespace EPIPaperISexticProj.OriginalCubicFactorAlgebra

universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

theorem quadratic_map (f : A →+* B) (u v x y : A) :
    f (literalOriginalY0Quadratic u v x y) =
      literalOriginalY0Quadratic (f u) (f v) (f x) (f y) := by
  simp only [literalOriginalY0Quadratic, literalOriginalY0QuadUU, literalOriginalY0QuadUV,
    literalOriginalY0QuadVV, map_add, map_mul, map_sub, map_pow, map_ofNat]

theorem low_coefficients_zero_map (f : A →+* B) (u v : A)
    (h : literalOriginalY0Scalar u v = 0 ∧ literalOriginalY0LinearU u v = 0 ∧
      literalOriginalY0LinearV u v = 0) :
    literalOriginalY0Scalar (f u) (f v) = 0 ∧ literalOriginalY0LinearU (f u) (f v) = 0 ∧
      literalOriginalY0LinearV (f u) (f v) = 0 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [literalOriginalY0Scalar, map_sub, map_add, map_mul, map_pow, map_ofNat,
      map_zero] using congrArg f h.1
  · simpa only [literalOriginalY0LinearU, map_sub, map_add, map_mul, map_pow, map_ofNat,
      map_zero] using congrArg f h.2.1
  · simpa only [literalOriginalY0LinearV, map_sub, map_add, map_mul, map_pow, map_ofNat,
      map_zero] using congrArg f h.2.2

theorem translated_sextic_factor (u v t a b : A)
    (h : literalOriginalY0Scalar u v = 0 ∧ literalOriginalY0LinearU u v = 0 ∧
      literalOriginalY0LinearV u v = 0) :
    ∃ w : A, literalOriginalY0Scalar (u+t*a) (v+t*b) =
      t^2 * (literalOriginalY0Quadratic u v a b + t*w) := by
  let P : Ideal A := Ideal.span {t}
  have ht : t ∈ P := Ideal.mem_span_singleton_self t
  have ha : t*a ∈ P := Ideal.mul_mem_right _ _ ht
  have hb : t*b ∈ P := Ideal.mul_mem_right _ _ ht
  have hQ : literalOriginalY0Quadratic u v (t*a) (t*b) =
      t^2 * literalOriginalY0Quadratic u v a b := by
    unfold literalOriginalY0Quadratic
    ring
  have hR : literalOriginalY0Scalar (u+t*a) (v+t*b) -
      t^2 * literalOriginalY0Quadratic u v a b ∈ P^3 := by
    simpa only [h.1,h.2.1,h.2.2,zero_mul,zero_add,hQ] using
      literalOriginalY0Taylor2_mem_cube P u v (t*a) (t*b) ha hb
  change literalOriginalY0Scalar (u+t*a) (v+t*b) -
      t^2 * literalOriginalY0Quadratic u v a b ∈ (Ideal.span ({t} : Set A))^3 at hR
  rw [Ideal.span_singleton_pow] at hR
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hR
  refine ⟨w, ?_⟩
  calc
    _ = t^3*w + t^2*literalOriginalY0Quadratic u v a b := sub_eq_iff_eq_add.mp hw
    _ = _ := by ring

theorem factor_across_equiv (e : A ≃+* B) (F t x y a b : A) (w : B)
    (h : e F = (e t)^2 * (literalOriginalY0Quadratic (e x) (e y) (e a) (e b) + e t*w)) :
    F = t^2 * (literalOriginalY0Quadratic x y a b + t*e.symm w) := by
  have hQ : e (literalOriginalY0Quadratic x y a b) =
      literalOriginalY0Quadratic (e x) (e y) (e a) (e b) := quadratic_map e.toRingHom x y a b
  apply e.injective
  calc
    e F = (e t)^2 * (literalOriginalY0Quadratic (e x) (e y) (e a) (e b) + e t*w) := h
    _ = _ := by
      rw [map_mul, map_pow, map_add, map_mul, hQ, e.apply_symm_apply]

end EPIPaperISexticProj.OriginalCubicFactorAlgebra
