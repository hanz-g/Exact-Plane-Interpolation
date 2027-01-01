import EPIProjSignedNativeChartRatioTransition

/-! The unit on the actual common Proj open is the literal g/f
fraction with reciprocal f/g, not an existentially rescaled scalar. -/
noncomputable section
namespace EPI.ProjSignedHomogeneousShift
open AlgebraicGeometry Opposite HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

theorem signedOrderedRatio_mul_reciprocal {f g : A}
    (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g) :
    signedOrderedRatio G hf hg U hF * signedOrderedRatio G hg hf U hG = (1 : Γ(Proj G,U)) := by
  refine Subtype.ext (funext fun (x : U) => HomogeneousLocalization.val_injective _ ?_)
  let _ := x.val.isPrime
  let f₀ : x.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨f,hF x.property⟩
  let g₀ : x.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨g,hG x.property⟩
  let a := signedOrderedRatio G hf hg U hF
  let b := signedOrderedRatio G hg hf U hG
  have ha : (a.val x).val = Localization.mk g f₀ := by
    simpa only [pow_one] using signedHomogeneousChartCoeff_value G g hg hf U hF x
  have hb : (b.val x).val = Localization.mk f g₀ := by
    simpa only [pow_one] using signedHomogeneousChartCoeff_value G f hf hg U hG x
  have h₁ : ((a*b).val x).val = (a.val x).val * (b.val x).val :=
    (congrArg HomogeneousLocalization.val (Proj.mul_apply G a b x)).trans
      (HomogeneousLocalization.val_mul _ _)
  have h₂ : ((1 : Γ(Proj G,U)).val x).val = 1 :=
    (congrArg HomogeneousLocalization.val (Proj.one_apply (𝒜 := G) x)).trans
      HomogeneousLocalization.val_one
  have hm : Localization.mk g f₀ * Localization.mk f g₀ = 1 := by
    rw [Localization.mk_mul,mul_comm g f]
    exact Localization.mk_self (f₀*g₀)
  exact h₁.trans ((congrArg₂ (·*·) ha hb).trans (hm.trans h₂.symm))

def signedOrderedRatioUnit {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g) :
    (Γ(Proj G,U))ˣ where
  val := signedOrderedRatio G hf hg U hF
  inv := signedOrderedRatio G hg hf U hG
  val_inv := signedOrderedRatio_mul_reciprocal G hf hg U hF hG
  inv_val := signedOrderedRatio_mul_reciprocal G hg hf U hG hF

@[simp] theorem signedOrderedRatioUnit_val {f g : A}
    (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g) :
    (↑(signedOrderedRatioUnit G hf hg U hF hG) : Γ(Proj G,U)) =
      signedOrderedRatio G hf hg U hF := rfl

@[simp] theorem signedOrderedRatioUnit_inv {f g : A}
    (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g) :
    (↑((signedOrderedRatioUnit G hf hg U hF hG)⁻¹) : Γ(Proj G,U)) =
      signedOrderedRatio G hg hf U hG := rfl

end EPI.ProjSignedHomogeneousShift
