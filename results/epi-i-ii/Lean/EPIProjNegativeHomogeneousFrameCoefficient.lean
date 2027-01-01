import EPIProjNegativeHomogeneousMultiplication

/-! On the genuine D(f), the inverse homogeneous frame of O(-D)
is a scalar basis and a different homogeneous multiplication F
sends it to the actual native function F/f. -/
noncomputable section
namespace EPI.ProjNegativeHomogeneousMultiplication
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules EPI.ProjHomogeneousSectionFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {D : ℕ} {f : A} (hf : f ∈ G D) {V : (Proj G).Opens} (hV : V ≤ Proj.basicOpen G f)

theorem negativeHomogeneousMulLinear_inverse_self :
    negativeHomogeneousMulLinear G f hf V (inverseHomogeneousFrame G f hf hV) = 1 := by
  refine Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ ?_)
  exact (negativeHomogeneousMulLinear_val G f hf V (inverseHomogeneousFrame G f hf hV) x).trans
    ((homogeneous_inverse_mul_frame G f hf hV x).trans HomogeneousLocalization.val_one.symm)

private theorem negativeHomogeneousMulLinear_reconstruct
    (s : Γ(Proj.twistingSheaf G (-(D : ℤ)),V)) :
    negativeHomogeneousMulLinear G f hf V s • inverseHomogeneousFrame G f hf hV = s := by
  apply Proj.twistingSheaf.ext
  intro x
  rw [Proj.twistingSheaf.smul_apply,negativeHomogeneousMulLinear_val]
  calc
    _ = s.val x * ((inverseHomogeneousFrame G f hf hV).val x * (homogeneousFrame G f hf V).val x) := by
      ac_rfl
    _ = s.val x := by rw [homogeneous_inverse_mul_frame,mul_one]

def negativeHomogeneousFrameLinearEquiv :
    Γ(Proj G,V) ≃ₗ[Γ(Proj G,V)] Γ(Proj.twistingSheaf G (-(D : ℤ)),V) :=
  LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton _ _ (inverseHomogeneousFrame G f hf hV))
    (negativeHomogeneousMulLinear G f hf V)
    (LinearMap.ext (negativeHomogeneousMulLinear_reconstruct G hf hV))
    (LinearMap.ext (fun a => by
      change negativeHomogeneousMulLinear G f hf V (a • inverseHomogeneousFrame G f hf hV) = a
      rw [_root_.map_smul,negativeHomogeneousMulLinear_inverse_self,smul_eq_mul,mul_one]))

theorem negativeHomogeneousMultiplication_on_inverse_frame (F : A) (hF : F ∈ G D) :
    (negativeHomogeneousMultiplication G F hF).app V (inverseHomogeneousFrame G f hf hV) =
      (Proj G).presheaf.map (homOfLE hV).op (Proj.awayToSection G f
        (Away.mk G hf 1 F (by simpa only [one_nsmul] using hF))) := by
  rw [negativeHomogeneousMultiplication_app]
  refine Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ ?_)
  let z : Proj.basicOpen G f := ⟨x.val,hV x.property⟩
  let y : Ideal.primeCompl x.val.asHomogeneousIdeal.toIdeal (hp := x.val.isPrime) :=
    ⟨f,hV x.property⟩
  have hInv : (inverseHomogeneousFrame G f hf hV).val x = Localization.mk (1 : A) y := rfl
  have hPos : (homogeneousFrame G F hF V).val x = Localization.mk F 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := G) rfl V ⟨F,hF⟩ x
  have hFrac : ((Proj.awayToSection G f
      (Away.mk G hf 1 F (by simpa only [one_nsmul] using hF))).val z).val =
        Localization.mk F y := by
    simpa only [pow_one,y] using (Proj.val_awayToSection_mk_apply (𝒜 := G) hf 1 F
      (by simpa only [one_nsmul] using hF) z)
  change ((negativeHomogeneousMulLinear G F hF V
      (inverseHomogeneousFrame G f hf hV)).val x).val = _
  have hVal := negativeHomogeneousMulLinear_val G F hF V
    (inverseHomogeneousFrame G f hf hV) (show V from x)
  have hMul : Localization.mk (1 : A) y * Localization.mk F 1 = Localization.mk F y := by
    simpa only [one_mul,mul_one] using Localization.mk_mul (1 : A) F y 1
  exact hVal.trans ((congrArg₂ (· * ·) hInv hPos).trans (hMul.trans hFrac.symm))

end EPI.ProjNegativeHomogeneousMultiplication
