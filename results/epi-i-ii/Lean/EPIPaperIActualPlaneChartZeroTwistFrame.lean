import EPIPaperIActualPlaneChartZeroTwistFrameCore
import EPIPaperIActualPlaneChartZeroSectionReadback
import EPIPaperIActualPlaneChartZeroHomogeneousFraction

/-! Original true frame coefficient and Γ pullback, independently of the frame-pair proof. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame

open EPIPaperI.ActualPlaneChartZero.Fractions
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Restriction of the genuine original homogeneous section F/1 to D₊(X₀). -/
def homogeneousRestriction (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    Γ(Proj.twistingSheaf (grade K) (d : ℤ), originalOpen K) :=
  (Proj.twistingSheaf (grade K) (d : ℤ)).presheaf.map
    (homOfLE (show originalOpen K ≤ ⊤ from le_top)).op
    (Proj.toTwistingSheaf (grade K) (rfl : (d : ℤ) = (d : ℤ)) ⊤ ⟨F, hF⟩)

/-- The actual O(D₊(X₀)) coefficient is the fraction F/X₀ᵈ. -/
def frameCoefficient (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    Γ(originalPlane K, originalOpen K) :=
  (Proj.awayToSection (grade K) (planeX₀ K)).hom (homogeneousFraction K d F hF)

private theorem homogeneousRestriction_val (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d)
    (x : originalOpen K) :
    (homogeneousRestriction K d F hF).val x = Localization.mk F 1 := by
  have hRes : homogeneousRestriction K d F hF =
      Proj.toTwistingSheaf (grade K) (rfl : (d : ℤ) = (d : ℤ)) (originalOpen K) ⟨F, hF⟩ :=
    Proj.res_toTwistingSheaf (𝒜 := grade K) (rfl : (d : ℤ) = (d : ℤ))
      (homOfLE (show originalOpen K ≤ ⊤ from le_top)) ⟨F, hF⟩
  exact (congrArg (fun s : Γ(Proj.twistingSheaf (grade K) (d : ℤ), originalOpen K) =>
    s.val x) hRes).trans (Proj.toTwistingSheaf_apply_apply (𝒜 := grade K)
      (rfl : (d : ℤ) = (d : ℤ)) (originalOpen K) ⟨F, hF⟩ x)

private theorem frameCoefficient_val (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d)
    (x : originalOpen K) :
    ((frameCoefficient K d F hF).val x).val = Localization.mk F (denominatorAt K d x) := by
  have hn : F ∈ grade K (d • (1 : ℕ)) := by
    simpa only [Nat.nsmul_eq_mul, mul_one] using hF
  exact Proj.val_awayToSection_mk_apply (𝒜 := grade K) (planeX₀_degree K) d F hn x

private theorem frac_mul_den {R : Type*} [CommRing R] {M : Submonoid R} (a : R) (s : M) :
    Localization.mk a s * Localization.mk (s : R) 1 = Localization.mk a (1 : M) := by
  have hs : Localization.mk (s : R) (1 : M) = (algebraMap R (Localization M)) (s : R) :=
    Localization.mk_one_eq_algebraMap _
  have ha : Localization.mk a (1 : M) = (algebraMap R (Localization M)) a :=
    Localization.mk_one_eq_algebraMap _
  exact (congrArg₂ (fun x y : Localization M => x * y) (Localization.mk_eq_mk'_apply a s) hs).trans
    ((IsLocalization.mk'_spec (Localization M) a s).trans ha.symm)

/-- F/1, restricted as a section of the actual twist, is (F/X₀ᵈ) times
the original X₀ frame, using the actual action of the structure sheaf. -/
theorem homogeneous_restriction_eq_frame (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    homogeneousRestriction K d F hF = frameCoefficient K d F hF • x₀Frame K d := by
  refine Proj.twistingSheaf.ext fun x => ?_
  let s := denominatorAt K d x
  have hValues : ((frameCoefficient K d F hF).val x).val * (x₀Frame K d).val x =
      Localization.mk F s * Localization.mk (s : Poly₃ K) 1 :=
    congrArg₂ (fun a b : localAt K x => a * b) (frameCoefficient_val K d F hF x)
      (x₀Frame_val K d x)
  have hS :
      (frameCoefficient K d F hF • x₀Frame K d).val x = Localization.mk F 1 :=
    (Proj.twistingSheaf.smul_apply (frameCoefficient K d F hF) (x₀Frame K d) x).trans
      (hValues.trans (frac_mul_den F s))
  exact (homogeneousRestriction_val K d F hF x).trans hS.symm

/-- Pull the original frame coefficient back along the exact affine
parameterization, and read the same polynomial F(1,u,v) in the same field. -/
theorem frameCoefficient_appLE (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    ((parameterization K).appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K)).hom
        (frameCoefficient K d F hF) =
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (coordinateEvaluation K F) :=
  (parameterization_appLE_awayToSection K (homogeneousFraction K d F hF)).trans
    (congrArg (fun a : Poly₂ K => (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom a)
      (dehomogenize_homogeneousFraction K d F hF))

end
end EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
