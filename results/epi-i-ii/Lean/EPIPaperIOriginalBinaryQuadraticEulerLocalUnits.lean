import EPIPaperISexticProjectiveCover
import EPIProjSignedHomogeneousShift
import EPIProjNegativeHomogeneousFrameCoefficient

/-! Paper I, Lemma 2.4. On every open where the literal degree-two form Q does not vanish, its
two signed multiplication arrows in the actual Euler sequence are sectionwise bijective. The
inverse of the first is multiplication by the actual section 1/Q; the second is the inverse of
the already native negative homogeneous frame. -/
noncomputable section
namespace EPIPaperI.OriginalBinaryQuadraticEulerLocalUnits
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPI.ProjSignedHomogeneousShift EPI.ProjHomogeneousSectionFrame
open EPI.ProjNegativeHomogeneousMultiplication
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u

private abbrev J (K : Type u) [Field K] := Proj (EPIPaperISexticProj.grade K)
private abbrev L (K : Type u) [Field K] (n : ℤ) : (J K).Modules :=
  Proj.twistingSheaf (EPIPaperISexticProj.grade K) n

theorem original_binary_quadratic_euler_multiplication_bijective
    (K : Type u) [Field K] (Q : MvPolynomial (Fin 2) K)
    (hQ : Q ∈ EPIPaperISexticProj.grade K 2)
    (V : (J K).Opens) (hV : V ≤ Proj.basicOpen (EPIPaperISexticProj.grade K) Q) :
    Function.Bijective (fun s : Γ(L K (-4), V) =>
      (signedHomogeneousShift (EPIPaperISexticProj.grade K) Q hQ (-4)).app V s) ∧
    Function.Bijective (fun s : Γ(L K (-2), V) =>
      (negativeHomogeneousMultiplication (EPIPaperISexticProj.grade K) Q hQ).app V s) := by
  let G := EPIPaperISexticProj.grade K
  let inv : Γ(L K (-2),V) := inverseHomogeneousFrame G Q hQ hV
  let f (s : Γ(L K (-4),V)) : Γ(L K (-2),V) :=
    (signedHomogeneousShift G Q hQ (-4)).app V s
  let g (s : Γ(L K (-2),V)) : Γ(L K (-4),V) :=
    Proj.twistingSheaf.mul G V (-2) (-2) inv s
  have hInv (x : V) : inv.val x * Localization.mk Q 1 = 1 := by
    have hPos : (homogeneousFrame G Q hQ V).val x = Localization.mk Q 1 :=
      Proj.toTwistingSheaf_apply_apply (𝒜 := G) rfl V ⟨Q,hQ⟩ x
    exact (congrArg (fun z => inv.val x * z) hPos).symm.trans
      (homogeneous_inverse_mul_frame G Q hQ hV x)
  have hLeft : Function.LeftInverse g f := by
    intro s
    apply Proj.twistingSheaf.ext
    intro x
    calc
      (g (f s)).val x = inv.val x * (f s).val x := rfl
      _ = inv.val x * (s.val x * Localization.mk Q 1) := by
        rw [show (f s).val x = s.val x * Localization.mk Q 1 from
          signedHomogeneousShift_value G Q hQ (-4) V s x]
      _ = s.val x * (inv.val x * Localization.mk Q 1) := by ac_rfl
      _ = s.val x := by rw [hInv x,mul_one]
  have hRight : Function.RightInverse g f := by
    intro s
    apply Proj.twistingSheaf.ext
    intro x
    calc
      (f (g s)).val x = (g s).val x * Localization.mk Q 1 :=
        signedHomogeneousShift_value G Q hQ (-4) V (g s) x
      _ = (inv.val x * s.val x) * Localization.mk Q 1 := rfl
      _ = s.val x * (inv.val x * Localization.mk Q 1) := by ac_rfl
      _ = s.val x := by rw [hInv x,mul_one]
  constructor
  · change Function.Bijective f
    exact ⟨hLeft.injective,hRight.surjective⟩
  · change Function.Bijective (fun s : Γ(L K (-2),V) =>
      negativeHomogeneousMulLinear G Q hQ V s)
    exact (negativeHomogeneousFrameLinearEquiv G hQ hV).symm.bijective

end EPIPaperI.OriginalBinaryQuadraticEulerLocalUnits
