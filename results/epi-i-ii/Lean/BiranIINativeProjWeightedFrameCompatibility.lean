import EPIProjSignedNativeChartRatioTransition

/-! In the genuine two Proj frames, compatibility of actual twisted
sections reads back as compatibility of their ring coefficients. -/
namespace BiranII.NativeProjWeightedFrameCompatibility
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

theorem native_actual_twist_coefficient_compatibility
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (V : (Proj G).Opens) (hF : V ≤ Proj.basicOpen G f) (hG : V ≤ Proj.basicOpen G g)
    (n : ℕ) (a : Γ(Proj G, Proj.basicOpen G f)) (b : Γ(Proj G, Proj.basicOpen G g)) :
    let M := Proj.twistingSheaf G (n : ℤ)
    let zU := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf (Proj.basicOpen G f) le_rfl
    let wW := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) g hg (Proj.basicOpen G g) le_rfl
    M.presheaf.map (homOfLE hF).op (a • zU) = M.presheaf.map (homOfLE hG).op (b • wW) →
      (Proj G).presheaf.map (homOfLE hF).op a =
        (signedOrderedRatio G hf hg V hF) ^ n * (Proj G).presheaf.map (homOfLE hG).op b := by
  intro M zU wW h
  let zV := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf V hF
  let wV := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) g hg V hG
  let c : Γ(Proj G,V) := (Proj G).presheaf.map (homOfLE hF).op a
  let d : Γ(Proj G,V) := (Proj G).presheaf.map (homOfLE hG).op b
  let ratio := signedOrderedRatio G hf hg V hF
  have h' : c • zV = d • wV := h
  have ht : wV = ratio ^ n • zV := by
    simpa only [Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, mul_one] using
      signedNativeChartGenerator_reciprocal_transition G hf hg V hF hG (n : ℤ)
  change c = ratio ^ n * d
  apply (Proj.twistingSheaf.epiThinChartSectionsLinearEquiv (n : ℤ) f hf V hF).injective
  change c • zV = (ratio ^ n * d) • zV
  rw [mul_comm (ratio ^ n) d, mul_smul, ← ht]
  exact h'

end
end BiranII.NativeProjWeightedFrameCompatibility
