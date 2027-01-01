import EPIPaperICriticalProjectiveX0WeightFrame

/-! Original native O(D) frame on every D₊X₀ subopen, over the original
coefficient ring (possibly nonreduced). No abstract line-bundle replacement
or additional Tau Tensor/Product closure. -/
namespace EPIPaperI.CriticalProperRelativeTwistFrame

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev PlaneProj := Proj (planeGrading R)
abbrev Twist (n : ℤ) := Proj.twistingSheaf (planeGrading R) n

abbrev xZeroFrameOn (D : ℕ) (V : (PlaneProj R).Opens) :
    Γ(Twist R (D : ℤ), V) :=
  Proj.toTwistingSheaf (planeGrading R) rfl V ⟨xZero R ^ D, xZero_pow_degree R D⟩

def xZeroInverseFrameOn (D : ℕ) {V : (PlaneProj R).Opens} (hV : V ≤ XZeroOpen R) :
    Γ(Twist R (-(D : ℤ)), V) :=
  Proj.twistingSheaf.const (𝒜 := planeGrading R) (i := D) (j := 0)
    (add_neg_cancel (D : ℤ)).symm 1 (xZero R ^ D)
    SetLike.GradedOne.one_mem (xZero_pow_degree R D) V
    (fun x hx hn ↦ hV hx (x.isPrime.mem_of_pow_mem D hn))

private def denominatorAt (D : ℕ) {V : (PlaneProj R).Opens} (hV : V ≤ XZeroOpen R)
    (x : V) : Ideal.primeCompl x.val.asHomogeneousIdeal.toIdeal (hp := x.val.isPrime) :=
  ⟨xZero R ^ D, fun hn ↦ hV x.property (x.val.isPrime.mem_of_pow_mem D hn)⟩

theorem frame_product_at_actual_point (D : ℕ) {V : (PlaneProj R).Opens}
    (hV : V ≤ XZeroOpen R) (x : V) :
    (xZeroInverseFrameOn R D hV).val x * (xZeroFrameOn R D V).val x = 1 := by
  let s := denominatorAt R D hV x
  have hInv : (xZeroInverseFrameOn R D hV).val x =
      Localization.mk (1 : MvPolynomial (Fin 3) R) s := rfl
  have hPos : (xZeroFrameOn R D V).val x =
      Localization.mk (xZero R ^ D) 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := planeGrading R)
      (rfl : (D : ℤ) = (D : ℤ)) V ⟨xZero R ^ D, xZero_pow_degree R D⟩ x
  have hMul : Localization.mk (1 : MvPolynomial (Fin 3) R) s *
      Localization.mk (s : MvPolynomial (Fin 3) R) 1 =
        Localization.mk (s : MvPolynomial (Fin 3) R) s := by
    simpa only [one_mul, mul_one] using
      Localization.mk_mul (1 : MvPolynomial (Fin 3) R) (s : MvPolynomial (Fin 3) R) s 1
  rw [hInv, hPos]
  exact hMul.trans (Localization.mk_self s)

private def zeroTwistCoordinate (n : ℤ) (hn : n = 0) (V : (PlaneProj R).Opens) :
    Γ(Twist R n, V) ≃ₗ[Γ(PlaneProj R, V)] Γ(PlaneProj R, V) := by
  subst n
  exact (Proj.sectionsLinearEquivTwistingSheafZero (planeGrading R) V).symm

private theorem zeroTwistCoordinate_val (n : ℤ) (hn : n = 0) (V : (PlaneProj R).Opens)
    (s : Γ(Twist R n, V)) (x : V) :
    (((zeroTwistCoordinate R n hn V) s).val x).val = s.val x := by
  subst n
  exact Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val (𝒜 := planeGrading R) V s x

def xZeroCoordinateOn (D : ℕ) {V : (PlaneProj R).Opens} (hV : V ≤ XZeroOpen R) :
    Γ(Twist R (D : ℤ), V) →ₗ[Γ(PlaneProj R, V)] Γ(PlaneProj R, V) :=
  (zeroTwistCoordinate R (-(D : ℤ) + D) (neg_add_cancel (D : ℤ)) V).toLinearMap.comp
    (Proj.twistingSheaf.mul (planeGrading R) V (-(D : ℤ)) (D : ℤ) (xZeroInverseFrameOn R D hV))

theorem xZeroCoordinateOn_val (D : ℕ) {V : (PlaneProj R).Opens} (hV : V ≤ XZeroOpen R)
    (s : Γ(Twist R (D : ℤ), V)) (x : V) :
    ((xZeroCoordinateOn R D hV s).val x).val =
      (xZeroInverseFrameOn R D hV).val x * s.val x :=
  (zeroTwistCoordinate_val R (-(D : ℤ) + D) (neg_add_cancel (D : ℤ)) V
    (Proj.twistingSheaf.mul (planeGrading R) V (-(D : ℤ)) (D : ℤ)
      (xZeroInverseFrameOn R D hV) s) x).trans
    (Proj.twistingSheaf.mul_apply (xZeroInverseFrameOn R D hV) s x)

theorem xZeroCoordinateOn_frame (D : ℕ) {V : (PlaneProj R).Opens} (hV : V ≤ XZeroOpen R) :
    xZeroCoordinateOn R D hV (xZeroFrameOn R D V) = 1 := by
  refine Subtype.ext (funext (fun (x : V) ↦ HomogeneousLocalization.val_injective _ ?_))
  exact (xZeroCoordinateOn_val R D hV (xZeroFrameOn R D V) x).trans
    ((frame_product_at_actual_point R D hV x).trans HomogeneousLocalization.val_one.symm)

theorem xZeroCoordinateOn_smul_frame (D : ℕ) {V : (PlaneProj R).Opens} (hV : V ≤ XZeroOpen R)
    (s : Γ(Twist R (D : ℤ), V)) :
    xZeroCoordinateOn R D hV s • xZeroFrameOn R D V = s := by
  apply Proj.twistingSheaf.ext
  intro x
  rw [Proj.twistingSheaf.smul_apply, xZeroCoordinateOn_val]
  calc
    _ = ((xZeroInverseFrameOn R D hV).val x * (xZeroFrameOn R D V).val x) * s.val x :=
      mul_right_comm _ _ _
    _ = s.val x := by rw [frame_product_at_actual_point, one_mul]

def originalSubopenFrameLinearEquiv (D : ℕ) {V : (PlaneProj R).Opens} (hV : V ≤ XZeroOpen R) :
    Γ(PlaneProj R, V) ≃ₗ[Γ(PlaneProj R, V)] Γ(Twist R (D : ℤ), V) :=
  LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton _ _ (xZeroFrameOn R D V))
    (xZeroCoordinateOn R D hV)
    (LinearMap.ext (xZeroCoordinateOn_smul_frame R D hV))
    (LinearMap.ext (fun a ↦ by
      change xZeroCoordinateOn R D hV (a • xZeroFrameOn R D V) = a
      rw [map_smul, xZeroCoordinateOn_frame, smul_eq_mul, mul_one]))

theorem originalSubopenFrameLinearEquiv_one (D : ℕ) {V : (PlaneProj R).Opens} (hV : V ≤ XZeroOpen R) :
    originalSubopenFrameLinearEquiv R D hV 1 = xZeroFrameOn R D V := by
  change (1 : Γ(PlaneProj R, V)) • xZeroFrameOn R D V = xZeroFrameOn R D V
  exact one_smul (Γ(PlaneProj R, V)) (xZeroFrameOn R D V)

end
end EPIPaperI.CriticalProperRelativeTwistFrame
