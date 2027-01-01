import EPIPaperIActualPlaneChartZeroTwistFrameCore

/-! Transition of the original O(d) frames on the true intersection of
D₊(X₀) and D₊(X₁). No affine identification of the second open is needed. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistTransition

open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev planeX₁ : Poly₃ K := MvPolynomial.X (1 : Fin 3)
abbrev originalOpen₁ : (originalPlane K).Opens := Proj.basicOpen (grade K) (planeX₁ K)
abbrev overlap01 : (originalPlane K).Opens := originalOpen K ⊓ originalOpen₁ K

theorem overlap01_eq_basicOpen_mul :
    overlap01 K = Proj.basicOpen (grade K) (planeX₀ K * planeX₁ K) :=
  (Proj.basicOpen_mul (grade K) (planeX₀ K) (planeX₁ K)).symm

def inclusion₀ : overlap01 K ⟶ originalOpen K := homOfLE inf_le_left
def inclusion₁ : overlap01 K ⟶ originalOpen₁ K := homOfLE inf_le_right

private theorem planeX₁_mem : planeX₁ K ∈ grade K (1 : ℕ) :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K 1)

private theorem planeX₁_power_mem (d : ℕ) : (planeX₁ K) ^ d ∈ grade K d := by
  simpa only [Nat.nsmul_eq_mul, mul_one] using SetLike.pow_mem_graded d (planeX₁_mem K)

/-- X₁ᵈ/1 in the actual O(d) on the original second open. -/
def x₁Frame (d : ℕ) :
    Γ(Proj.twistingSheaf (grade K) (d : ℤ), originalOpen₁ K) :=
  Proj.toTwistingSheaf (grade K) (rfl : (d : ℤ) = (d : ℤ)) (originalOpen₁ K)
    ⟨(planeX₁ K) ^ d, planeX₁_power_mem K d⟩

/-- The original ratio restricts as a genuine structure section on the overlap. -/
def overlapRatio01 : Γ(originalPlane K, overlap01 K) :=
  ((originalPlane K).presheaf.map (inclusion₀ K).op).hom
    ((Proj.awayToSection (grade K) (planeX₀ K)).hom (coordinateRatio K (0 : Fin 2)))

def x₀FrameOnOverlap (d : ℕ) :
    Γ(Proj.twistingSheaf (grade K) (d : ℤ), overlap01 K) :=
  (Proj.twistingSheaf (grade K) (d : ℤ)).presheaf.map (inclusion₀ K).op (x₀Frame K d)

def x₁FrameOnOverlap (d : ℕ) :
    Γ(Proj.twistingSheaf (grade K) (d : ℤ), overlap01 K) :=
  (Proj.twistingSheaf (grade K) (d : ℤ)).presheaf.map (inclusion₁ K).op (x₁Frame K d)

private abbrev overlapLocal (x : overlap01 K) :=
  ProjectiveSpectrum.TwistingSheaf.Localizations (grade K) x.val

private def overlapValue (x : overlap01 K) : Γ(originalPlane K, overlap01 K) →+* overlapLocal K x where
  toFun a := (a.val x).val
  map_zero' := HomogeneousLocalization.val_zero
  map_one' := HomogeneousLocalization.val_one
  map_add' a b := HomogeneousLocalization.val_add (a.val x) (b.val x)
  map_mul' a b := HomogeneousLocalization.val_mul (a.val x) (b.val x)

private theorem overlapRatio01_val (x : overlap01 K) :
    overlapValue K x (overlapRatio01 K) =
      Localization.mk (planeX₁ K) (denominatorAt K 1 (inclusion₀ K x)) := by
  have hn : planeX₁ K ∈ grade K (1 • (1 : ℕ)) := by
    simpa only [one_nsmul] using planeX₁_mem K
  exact Proj.val_awayToSection_mk_apply (𝒜 := grade K) (planeX₀_degree K) 1
    (planeX₁ K) hn (inclusion₀ K x)

private theorem x₀FrameOnOverlap_val (d : ℕ) (x : overlap01 K) :
    (x₀FrameOnOverlap K d).val x = Localization.mk ((planeX₀ K) ^ d) 1 :=
  (Proj.twistingSheaf.res_apply (inclusion₀ K) (x₀Frame K d) x).trans
    (x₀Frame_val K d (inclusion₀ K x))

private theorem x₁FrameOnOverlap_val (d : ℕ) (x : overlap01 K) :
    (x₁FrameOnOverlap K d).val x = Localization.mk ((planeX₁ K) ^ d) 1 :=
  (Proj.twistingSheaf.res_apply (inclusion₁ K) (x₁Frame K d) x).trans
    (Proj.toTwistingSheaf_apply_apply (𝒜 := grade K) (rfl : (d : ℤ) = (d : ℤ))
      (originalOpen₁ K) ⟨(planeX₁ K) ^ d, planeX₁_power_mem K d⟩ (inclusion₁ K x))

private theorem clear_local_denominator {R : Type*} [CommRing R] {M : Submonoid R}
    (a : R) (s : M) :
    Localization.mk a s * Localization.mk (s : R) 1 = Localization.mk a (1 : M) := by
  have hs : Localization.mk (s : R) (1 : M) = algebraMap R (Localization M) (s : R) :=
    Localization.mk_one_eq_algebraMap _
  have ha : Localization.mk a (1 : M) = algebraMap R (Localization M) a :=
    Localization.mk_one_eq_algebraMap _
  exact (congrArg₂ (fun u v : Localization M => u * v) (Localization.mk_eq_mk'_apply a s) hs).trans
    ((IsLocalization.mk'_spec (Localization M) a s).trans ha.symm)

/-- The pointwise same-ring transition of the two literal original frames. -/
theorem original_frame_transition_at (d : ℕ) (x : overlap01 K) :
    (x₁FrameOnOverlap K d).val x =
      ((overlapRatio01 K) ^ d • x₀FrameOnOverlap K d).val x := by
  let s := denominatorAt K 1 (inclusion₀ K x)
  have hDen : ((s ^ d : pointDenominators K (inclusion₀ K x)) : Poly₃ K) = (planeX₀ K) ^ d := by
    change ((planeX₀ K) ^ (1 : ℕ)) ^ d = (planeX₀ K) ^ d
    exact congrArg (fun a : Poly₃ K => a ^ d) (pow_one (planeX₀ K))
  have hRatioPow : overlapValue K x ((overlapRatio01 K) ^ d) =
      Localization.mk ((planeX₁ K) ^ d) (s ^ d) :=
    (map_pow (overlapValue K x) (overlapRatio01 K) d).trans
      ((congrArg (fun a : overlapLocal K x => a ^ d) (overlapRatio01_val K x)).trans
        (Localization.mk_pow d (planeX₁ K) s))
  have hX₀ : (x₀FrameOnOverlap K d).val x =
      Localization.mk ((s ^ d : pointDenominators K (inclusion₀ K x)) : Poly₃ K) 1 :=
    (x₀FrameOnOverlap_val K d x).trans
      (congrArg (fun a : Poly₃ K => (Localization.mk a 1 : overlapLocal K x)) hDen.symm)
  have hProd :
      overlapValue K x ((overlapRatio01 K) ^ d) * (x₀FrameOnOverlap K d).val x =
        Localization.mk ((planeX₁ K) ^ d) 1 :=
    (congrArg₂ (fun a b : overlapLocal K x => a * b) hRatioPow hX₀).trans
      (clear_local_denominator ((planeX₁ K) ^ d) (s ^ d))
  have hScaled : ((overlapRatio01 K) ^ d • x₀FrameOnOverlap K d).val x =
      Localization.mk ((planeX₁ K) ^ d) 1 :=
    (Proj.twistingSheaf.smul_apply ((overlapRatio01 K) ^ d) (x₀FrameOnOverlap K d) x).trans hProd
  exact (x₁FrameOnOverlap_val K d x).trans hScaled.symm

/-- Equality in the actual space of sections of O(d) on the genuine overlap. -/
theorem original_frame_transition (d : ℕ) :
    x₁FrameOnOverlap K d = (overlapRatio01 K) ^ d • x₀FrameOnOverlap K d :=
  Proj.twistingSheaf.ext (original_frame_transition_at K d)

end
end EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistTransition
