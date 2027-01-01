import EPIPaperISexticActualAffineImageE0CotangentMap
import EPIPaperISexticActualAffineImageE0Tangent

/-! The same affine E0 cotangent map's actual centered coordinate values and
surjectivity. No claim about a third branch, nodality, or the global Q. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]
variable (a r : K) (u : IsUnit a) (v : IsUnit (r*a))

/-- Original quotient coordinate with its value at the common point removed. -/
def actualAffineE0Centered (j : Fin 2) : ↥(actualAffineE0PointIdeal K a u) :=
  ⟨actualAffineImageJetCoord K j - algebraMap K (AffineImageRing K)
    (actualAffineImageParamRead K a u (actualAffineImageJetCoord K j)), by
      apply RingHom.mem_ker.mpr
      rw [map_sub, actualAffineImageParamRead_scalar K a u, sub_self]⟩

private theorem actualAffineImageJetLinear_center_read (b : K) (w : IsUnit b)
    (p : AffineImageRing K) (c : K) :
    (actualAffineImageParamJet K b w (p-algebraMap K (AffineImageRing K) c)).snd =
      (actualAffineImageParamJet K b w p).snd := by
  rw [map_sub, actualAffineImageParamJet_scalar K b w, TrivSqZeroExt.snd_sub]
  change _ - 0 = _
  exact sub_zero _

theorem actualAffineE0Cotangent_centered
    (ha : a^5*PaperISexticLift.U r = 1) (hr : PaperISexticLift.quartic r = 0) (j : Fin 2) :
    actualAffineE0Cotangent K a r u v ha hr
      ((actualAffineE0PointIdeal K a u).toCotangent (actualAffineE0Centered K a u j)) =
      (actualAffineImageJetCoefficient K a u j, actualAffineImageJetCoefficient K (r*a) v j) := by
  rw [actualAffineE0Cotangent_onClass K a r u v ha hr]
  exact Prod.ext
    (actualAffineImageJetLinear_center_read K a u _ _)
    (actualAffineImageJetLinear_center_read K (r*a) v _ _)

/-- Nonzero original determinant gives every pair of first-order values
already from the actual common affine image cotangent space. -/
theorem actualAffineE0Cotangent_surjective [CharZero K]
    (ha : a^5*PaperISexticLift.U r = 1) (hr : PaperISexticLift.quartic r = 0) :
    Function.Surjective (actualAffineE0Cotangent K a r u v ha hr) := by
  intro z
  let p := actualAffineImageJetCoefficient K a u 0
  let q := actualAffineImageJetCoefficient K a u 1
  let b := actualAffineImageJetCoefficient K (r*a) v 0
  let c := actualAffineImageJetCoefficient K (r*a) v 1
  let d := p*c-b*q
  have hd : d ≠ 0 := actualAffineImageE0_tangentDet_nonzero K a r u v ha hr
  let u₀ := (z.1*c-z.2*q)*d⁻¹
  let u₁ := (p*z.2-b*z.1)*d⁻¹
  refine ⟨u₀ • (actualAffineE0PointIdeal K a u).toCotangent (actualAffineE0Centered K a u 0)
    + u₁ • (actualAffineE0PointIdeal K a u).toCotangent (actualAffineE0Centered K a u 1), ?_⟩
  rw [map_add, map_smul, map_smul, actualAffineE0Cotangent_centered K a r u v ha hr,
    actualAffineE0Cotangent_centered K a r u v ha hr]
  apply Prod.ext
  · change u₀*p+u₁*q = z.1
    calc
      _ = z.1*(d*d⁻¹) := by
        dsimp only [u₀,u₁]
        change (z.1*c-z.2*q)*d⁻¹*p + (p*z.2-b*z.1)*d⁻¹*q =
          z.1*((p*c-b*q)*d⁻¹)
        ring
      _ = _ := by rw [mul_inv_cancel₀ hd, mul_one]
  · change u₀*b+u₁*c = z.2
    calc
      _ = z.2*(d*d⁻¹) := by
        dsimp only [u₀,u₁]
        change (z.1*c-z.2*q)*d⁻¹*b + (p*z.2-b*z.1)*d⁻¹*c =
          z.2*((p*c-b*q)*d⁻¹)
        ring
      _ = _ := by rw [mul_inv_cancel₀ hd, mul_one]

end EPIPaperISexticProj
