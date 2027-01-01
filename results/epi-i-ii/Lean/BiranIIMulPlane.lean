import BiranIIProducts

/-! Multiplication by any nonzero bounded polynomial acts injectively on
    each finite-dimensional space of bounded plane polynomials. -/
namespace BiranII
open Module LinearMap Polynomial
noncomputable section
variable {K : Type*} [Field K] [Infinite K] {d e : ℕ}

theorem cancel_plane {f g : Lower K d} {b : Lower K e} (hb : b ≠ 0)
    (h : planeValue f * planeValue b = planeValue g * planeValue b) : f = g := by
  have ex : ∃ p, planeValue b p ≠ 0 := by
    by_contra! hn
    exact hb (recover_coefficients (funext hn))
  obtain ⟨p,hp⟩ := ex
  apply values_injective K d
  funext z
  let w := z-p
  have hn : planeLine p w b ≠ 0 := by
    intro a
    have eq := planeLine_eval p w b 0
    rw [a,eval_zero,zero_smul,add_zero] at eq
    exact hp eq.symm
  have eq : planeLine p w f * planeLine p w b = planeLine p w g * planeLine p w b := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,planeLine_eval,planeLine_eval,planeLine_eval]
    exact congrFun h (p+t • w)
  have l := congrArg (Polynomial.eval (1:K)) (mul_right_cancel₀ hn eq)
  rw [planeLine_eval,planeLine_eval,one_smul,show p+w=z by rw [add_comm];exact sub_add_cancel _ _] at l
  exact l

def productCoeffs (b : Lower K (e+1)) (f : Lower K (d+1)) : Lower K (d+e+1) :=
  Classical.choose (bounded_product f b)

theorem product_value (b : Lower K (e+1)) (f : Lower K (d+1)) :
    planeValue (productCoeffs b f) = planeValue f * planeValue b :=
  Classical.choose_spec (bounded_product f b)

omit [Infinite K] in
theorem value_scalar (a : K) (f : Lower K d) :
    planeValue (a • f) = a • planeValue f := (polynomialValues K d).map_smul a f

def multiplyPlane (b : Lower K (e+1)) (d : ℕ) :
    Lower K (d+1) →ₗ[K] Lower K (d+e+1) where
  toFun := productCoeffs b
  map_add' := by
    intro f g
    apply values_injective K _
    change planeValue (productCoeffs b (f+g)) = planeValue (productCoeffs b f + productCoeffs b g)
    rw [product_value,value_add,value_add,product_value,product_value,add_mul]
  map_smul' := by
    intro a f
    apply values_injective K _
    change planeValue (productCoeffs b (a • f)) = planeValue (a • productCoeffs b f)
    rw [product_value,value_scalar,value_scalar,product_value,smul_mul_assoc]

theorem multiply_injective {b : Lower K (e+1)} (hb : b ≠ 0) (d : ℕ) :
    Function.Injective (multiplyPlane b d) := by
  intro f g h
  apply cancel_plane hb
  rw [← product_value,← product_value]
  exact congrArg planeValue (show productCoeffs b f = productCoeffs b g from h)

end
end BiranII
