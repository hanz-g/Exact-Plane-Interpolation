import EPIPaperITransformJetProfiles

/-! Pullback of a weighted profile only uses the other equation on
the central divisor. No factorization hypothesis on the fibre, no
relative primality of x and y and no upper bound on w enter here. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {x y t d g c z : A} {p q w a b : ℕ} {ρ : A →+* B}
variable {X Y T F : R}
variable [IsDomain A] [IsDomain B]

theorem Parameter.profile_map (P : Parameter ρ t) (hx : ρ x ≠ 0)
    (φ : R →+* A) (e : φ T = t) (eqx : φ X = c*x + t^q*z)
    (ey : Ideal.Quotient.mk (baseCurve x t) y ∣ Ideal.Quotient.mk (baseCurve x t) (φ Y))
    (hq : 0 < q) (h : F ∈ allowed X Y T q p a b w) :
    φ F ∈ allowed x y t q p a b w := by
  let π := Ideal.Quotient.mk (baseCurve x t)
  obtain ⟨v,hv⟩ := (allowed_expansion X Y T hq p a b w F).mp h
  have hf := allowed_le _ _ _ _ _ _ _ _ h
  have hg := initialWeightIdeal_le_of_coordinate_change q w eqx (map_weight φ e hf)
  have l := chart_read P hx φ e eqx (one_mul _).symm hq hf hg _ ((class_eq hf _).mpr hv)
  rw [one_smul] at l
  rw [P.flag hx hq hg,l]
  let u := φ ∘ (v * factor Y q p a b w)
  have eq : residuesAt x t (w/q+1) (shift c z u) = shift (π c) (π z) (π ∘ u) := by
    exact funext fun i => map_shift π c z u i
  rw [eq]
  apply shift_mem (profile_descends _ _ _ _ _)
  intro i
  rw [profileIdeals,Ideal.mem_span_singleton]
  change (π y)^_ ∣ π (φ (v i * Y^_))
  rw [map_mul,map_mul,map_pow,map_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ey _) _

theorem Parameter.profile_mod (P : Parameter ρ t) (hx : ρ x ≠ 0)
    (φ : R →+* A) (e : φ T = t) (eqx : φ X = c*x + t^q*z)
    (ey : Ideal.Quotient.mk (baseCurve x t) y ∣ Ideal.Quotient.mk (baseCurve x t) (φ Y))
    (reg : ∀ r, ρ x ∣ ρ d*r → ρ x ∣ r)
    (miss : IsCoprime (Ideal.Quotient.mk (baseCurve x t) y)
      (Ideal.Quotient.mk (baseCurve x t) d))
    (hq : 0 < q) (h : F ∈ allowed X Y T q p a b w)
    (f : φ F - d*g ∈ initialWeightIdeal x t q (w+1)) :
    g ∈ allowed x y t q p a b w := by
  apply P.cancel_profile hx hq reg miss
  exact (sub_sub_cancel (φ F) (d*g)) ▸
    (allowed x y t q p a b w).sub_mem (P.profile_map hx φ e eqx ey hq h)
      (Submodule.mem_sup_left f)

end
end EPI.Incidence.Coble.TwoWeights
