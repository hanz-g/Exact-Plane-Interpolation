import EPIPaperIActualPlaneChartZeroNativeScheme
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-! The original X₀ positive and negative frames and their exact native pairing. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem power_mem (d : ℕ) : (planeX₀ K) ^ d ∈ grade K d := by
  simpa only [Nat.nsmul_eq_mul, mul_one] using SetLike.pow_mem_graded d (planeX₀_degree K)

private theorem open_le_power (d : ℕ) :
    originalOpen K ≤ Proj.basicOpen (grade K) ((planeX₀ K) ^ d) :=
  fun x hx h => hx (x.isPrime.mem_of_pow_mem d h)

abbrev localAt (x : originalOpen K) :=
  ProjectiveSpectrum.TwistingSheaf.Localizations (grade K) x.val

/-- Use the proof from the actual projective point, not an inferred instance. -/
abbrev pointDenominators (x : originalOpen K) : Submonoid (Poly₃ K) :=
  Ideal.primeCompl x.val.asHomogeneousIdeal.toIdeal (hp := x.val.isPrime)

theorem planeX₀_power_notMem (d : ℕ) (x : originalOpen K) :
    (planeX₀ K) ^ d ∉ x.val.asHomogeneousIdeal.toIdeal :=
  fun h => x.property (x.val.isPrime.mem_of_pow_mem d h)

def denominatorAt (d : ℕ) (x : originalOpen K) : pointDenominators K x :=
  ⟨(planeX₀ K) ^ d, planeX₀_power_notMem K d x⟩

/-- The genuine positive frame X₀ᵈ/1 of O(d) on the original open. -/
def x₀Frame (d : ℕ) :
    Γ(Proj.twistingSheaf (grade K) (d : ℤ), originalOpen K) :=
  Proj.toTwistingSheaf (grade K) (rfl : (d : ℤ) = (d : ℤ))
    (originalOpen K) ⟨(planeX₀ K) ^ d, power_mem K d⟩

/-- The genuine inverse 1/X₀ᵈ in the native opposite twist. -/
def x₀InverseFrame (d : ℕ) :
    Γ(Proj.twistingSheaf (grade K) (-(d : ℤ)), originalOpen K) :=
  Proj.twistingSheaf.const (𝒜 := grade K) (n := -(d : ℤ)) (i := d) (j := 0)
    (add_neg_cancel (d : ℤ)).symm (1 : Poly₃ K) ((planeX₀ K) ^ d)
    SetLike.GradedOne.one_mem (power_mem K d) (originalOpen K) (open_le_power K d)

theorem x₀Frame_val (d : ℕ) (x : originalOpen K) :
    (x₀Frame K d).val x = Localization.mk ((planeX₀ K) ^ d) 1 :=
  Proj.toTwistingSheaf_apply_apply (𝒜 := grade K) (rfl : (d : ℤ) = (d : ℤ))
    (originalOpen K) ⟨(planeX₀ K) ^ d, power_mem K d⟩ x

private theorem x₀InverseFrame_val (d : ℕ) (x : originalOpen K) :
    (x₀InverseFrame K d).val x = Localization.mk (1 : Poly₃ K) (denominatorAt K d x) :=
  rfl

/-- The actual native pairing of the two frames is one in each localization. -/
theorem x₀Frame_pairing (d : ℕ) (x : originalOpen K) :
    (Proj.twistingSheaf.mul (grade K) (originalOpen K) (-(d : ℤ)) (d : ℤ)
      (x₀InverseFrame K d) (x₀Frame K d)).val x = 1 := by
  let s := denominatorAt K d x
  have hProduct : Localization.mk (1 : Poly₃ K) s * Localization.mk (s : Poly₃ K) 1 =
      Localization.mk (s : Poly₃ K) s := by
    simpa only [one_mul, mul_one] using (Localization.mk_mul (1 : Poly₃ K) (s : Poly₃ K) s 1)
  have hValues : (x₀InverseFrame K d).val x * (x₀Frame K d).val x =
      Localization.mk (1 : Poly₃ K) s * Localization.mk (s : Poly₃ K) 1 :=
    congrArg₂ (fun a b : localAt K x => a * b) (x₀InverseFrame_val K d x) (x₀Frame_val K d x)
  exact (Proj.twistingSheaf.mul_apply (x₀InverseFrame K d) (x₀Frame K d) x).trans
    (hValues.trans (hProduct.trans (Localization.mk_self s)))

end
end EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
