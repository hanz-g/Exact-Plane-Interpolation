import BiranIIMulPlane

/-! Product of residual sections with a fixed plane curve. -/
namespace BiranII
open Module LinearMap Polynomial
noncomputable section
variable {K : Type*} [Field K] {p : K × K}
  {m n k : ℕ} {f g : K × K → K}

theorem sum_vanishing (hf : vanishes m p f) (hg : vanishes n p g)
    (h : k ≤ m+n) : vanishes k p (f*g) := by
  intro w
  obtain ⟨F,hF,a⟩ := hf w
  obtain ⟨G,hG,b⟩ := hg w
  refine ⟨F*G,fun t => by rw [eval_mul,hF,hG,Pi.mul_apply],?_⟩
  apply (pow_dvd_pow (X : K[X]) h).trans
  rw [pow_add]
  exact mul_dvd_mul a b

variable {ι : Type*} [Infinite K]

theorem residual_dimension (x : ι → K × K) {a b c : ι → ℕ}
    (h : ∀ i, c i ≤ a i + b i)
    {e : ℕ} {g : Lower K (e+1)} (hg : g ≠ 0) (hB : atSites b x (e+1) g = 0)
    (d : ℕ) :
    planeDim a x (d+1) ≤ planeDim c x (d+e+1) := by
  let u := (multiplyPlane g d).comp (ker (atSites a x (d+1))).subtype
  have hu : ∀ z, u z ∈ ker (atSites c x (d+e+1)) := by
    intro z
    rw [mem_ker,site_zero_iff]
    intro i
    change vanishes _ _ (planeValue (productCoeffs g (z : Lower K (d+1))))
    rw [product_value]
    exact sum_vanishing ((site_zero_iff a x z.val).mp z.property i)
      ((site_zero_iff b x g).mp hB i) (h i)
  let j := u.codRestrict (ker (atSites c x (d+e+1))) hu
  have hj : Function.Injective j := by
    intro z y he
    exact Subtype.ext (multiply_injective hg d
      (show u z = u y from congrArg Subtype.val he))
  exact LinearMap.finrank_le_finrank_of_injective hj

end
end BiranII
