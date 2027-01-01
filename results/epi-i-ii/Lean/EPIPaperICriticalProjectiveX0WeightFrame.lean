import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-! The actual projective ambient coordinate and frame over an arbitrary
commutative ring, including the original DVR and its square-zero quotient.
Only restrictions of given homogeneous sections are asserted here. -/
namespace EPIPaperI.CriticalProjectiveX0WeightFrame
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (R : Type u) [CommRing R]

abbrev planeGrading := MvPolynomial.homogeneousSubmodule (Fin 3) R

abbrev xZero : MvPolynomial (Fin 3) R := X 0

abbrev XZeroOpen : (Proj (planeGrading R)).Opens :=
  Proj.basicOpen (planeGrading R) (xZero R)

theorem xZero_degree : xZero R ∈ planeGrading R 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R 0)

theorem xZero_pow_degree (d : ℕ) : xZero R ^ d ∈ planeGrading R d := by
  simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using SetLike.pow_mem_graded d (xZero_degree R)

theorem dehom_xZero :
    (TauCeti.dehomogenize (R := R) (0 : Fin 3)) (xZero R) = 1 := by
  rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]

def xZeroDehom : Away (planeGrading R) (xZero R) →+* MvPolynomial (Fin 2) R :=
  Away.lift (planeGrading R) (TauCeti.dehomogenize (R := R) (0 : Fin 3)).toRingHom
    ((dehom_xZero R).symm ▸ isUnit_one)

def normalizedHomogeneous {d : ℕ} (F : planeGrading R d) :
    Away (planeGrading R) (xZero R) :=
  Away.mk (planeGrading R) (xZero_degree R) d F.val
    (by simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using F.property)

theorem xZeroDehom_normalizedHomogeneous {d : ℕ} (F : planeGrading R d) :
    xZeroDehom R (normalizedHomogeneous R F) =
      TauCeti.dehomogenize (R := R) (0 : Fin 3) F.val := by
  have hF : F.val.IsHomogeneous d := (mem_homogeneousSubmodule _ _).mp F.property
  have hf := hF.aeval_awayXRatio (0 : Fin 3)
  change MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := R) (0 : Fin 3)) F.val =
    normalizedHomogeneous R F at hf
  rw [← hf]
  exact DFunLike.congr_fun
    (RingHom.lift_comp_aeval_awayXRatio
      (TauCeti.dehomogenize (R := R) (0 : Fin 3)).toRingHom 0 (dehom_xZero R)) F.val

def xZeroScalar {d : ℕ} (F : planeGrading R d) : Γ(Proj (planeGrading R), XZeroOpen R) :=
  Proj.awayToSection (planeGrading R) (xZero R) (normalizedHomogeneous R F)

def xZeroFrame (d : ℕ) :
    Γ(Proj.twistingSheaf (planeGrading R) (d : ℤ), XZeroOpen R) :=
  Proj.toTwistingSheaf (planeGrading R) rfl (XZeroOpen R) ⟨xZero R ^ d, xZero_pow_degree R d⟩

theorem restrict_homogeneous_eq_true_frame_smul {d : ℕ} (F : planeGrading R d) :
    (Proj.twistingSheaf (planeGrading R) (d : ℤ)).presheaf.map
      (homOfLE (le_top : XZeroOpen R ≤ ⊤)).op
      (Proj.toTwistingSheaf (planeGrading R) rfl ⊤ F) =
      xZeroScalar R F • xZeroFrame R d := by
  rw [Proj.res_toTwistingSheaf]
  apply Proj.twistingSheaf.ext
  intro x
  rw [Proj.toTwistingSheaf_apply_apply,
    Proj.twistingSheaf.smul_apply]
  have hscalar :
      ((xZeroScalar R F).val x).val =
        Localization.mk F.val
          ⟨xZero R ^ d, fun h ↦ x.property (x.val.isPrime.mem_of_pow_mem d h)⟩ :=
    Proj.val_awayToSection_mk_apply (xZero_degree R) d F.val
      (by simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using F.property) x
  rw [hscalar, xZeroFrame, Proj.toTwistingSheaf_apply_apply,
    Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.2 (Localization.r_of_eq ?_)
  change (xZero R ^ d * 1) * F.val = 1 * (F.val * xZero R ^ d)
  simp only [mul_one, mul_comm]

def xZeroParameterization :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) R)) ⟶ Proj (planeGrading R) :=
  Spec.map (CommRingCat.ofHom (xZeroDehom R)) ≫
    Proj.awayι (planeGrading R) (xZero R) (xZero_degree R) Nat.zero_lt_one

theorem top_le_xZeroParameterization_preimage :
    ⊤ ≤ (xZeroParameterization R) ⁻¹ᵁ XZeroOpen R := by
  have h :
      (Proj.awayι (planeGrading R) (xZero R) (xZero_degree R) Nat.zero_lt_one) ⁻¹ᵁ
        XZeroOpen R = ⊤ :=
    le_antisymm le_top (Proj.top_le_awayι_preimage_basicOpen (xZero_degree R) Nat.zero_lt_one)
  rw [xZeroParameterization, Scheme.Hom.comp_preimage, h, Scheme.Hom.preimage_top]

theorem xZeroParameterization_appLE_true_frame_coefficient {d : ℕ} (F : planeGrading R d) :
    (xZeroParameterization R).appLE (XZeroOpen R) ⊤
      (top_le_xZeroParameterization_preimage R) (xZeroScalar R F) =
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) R))).inv
          (TauCeti.dehomogenize (R := R) (0 : Fin 3) F.val) := by
  let f := CommRingCat.ofHom (xZeroDehom R)
  have h :=
    Proj.comp_awayι_appLE_awayToSection (xZero_degree R) Nat.zero_lt_one
      (Spec.map f) (top_le_xZeroParameterization_preimage R) (normalizedHomogeneous R F)
  have hnat := (Scheme.ΓSpecIso_inv_naturality f).symm
  have he := congrArg
    (fun g : CommRingCat.of (Away (planeGrading R) (xZero R)) ⟶
      Γ(Spec (CommRingCat.of (MvPolynomial (Fin 2) R)), ⊤) ↦ g (normalizedHomogeneous R F))
    hnat
  refine h.trans (he.trans ?_)
  exact congrArg
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) R))).inv.hom
    (xZeroDehom_normalizedHomogeneous R F)

end
end EPIPaperI.CriticalProjectiveX0WeightFrame
