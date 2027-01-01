import EPIPaperIActualNativeConormalPowerRatioProduct

/-! For each pole order n≥2, a product of the original degree-two and degree-three sections
is a true generator at the SAME marked origin, and its native ratio lies in the polynomial
image of the two original coordinate ratios. No global section basis is chosen. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry Matrix
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {D S : Scheme.{u}} {R : Type u} [CommRing R]

theorem actual_native_conormal_leading_pole_monomial
    (M : InvertibleSheaf D) (z : Γ(M.obj,⊤))
    (x : Γ((M.objTensorPow 2).obj,⊤)) (y : Γ((M.objTensorPow 3).obj,⊤))
    (O : S ⟶ D)
    (hx : O ⁻¹ᵁ (M.objTensorPow 2).obj.nonvanishingLocus x = ⊤)
    (hy : O ⁻¹ᵁ (M.objTensorPow 3).obj.nonvanishingLocus y = ⊤)
    (c : R →+* Γ(D,M.obj.nonvanishingLocus z)) :
    let f : Fin 2 → Γ(D,M.obj.nonvanishingLocus z) :=
      ![native_conormal_power_ratio M z 2 (by decide) x,native_conormal_power_ratio M z 3 (by decide) y]
    let E := MvPolynomial.eval₂Hom c f
    ∀ (n : ℕ) (hn : 2 ≤ n), ∃ w : Γ((M.objTensorPow n).obj,⊤),
      O ⁻¹ᵁ (M.objTensorPow n).obj.nonvanishingLocus w = ⊤ ∧
      ∃ F : MvPolynomial (Fin 2) R, E F = native_conormal_power_ratio M z n (by omega) w := by
  intro f E n
  have hX : E (MvPolynomial.X (0 : Fin 2)) = native_conormal_power_ratio M z 2 (by decide) x :=
    MvPolynomial.eval₂Hom_X' c f 0
  have hY : E (MvPolynomial.X (1 : Fin 2)) = native_conormal_power_ratio M z 3 (by decide) y :=
    MvPolynomial.eval₂Hom_X' c f 1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h₂ : n = 2
    · subst n
      exact ⟨x,hx,MvPolynomial.X 0,hX⟩
    by_cases h₃ : n = 3
    · subst n
      exact ⟨y,hy,MvPolynomial.X 1,hY⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    have hn' : n = k+4 := by omega
    clear hk
    subst n
    obtain ⟨w,hw,F,hF⟩ := ih (k+2) (by omega) (by omega)
    let w' := native_conormal_power_product M 2 (k+2) x w
    have hLoc : (M.objTensorPow (k+4)).obj.nonvanishingLocus w' =
        (M.objTensorPow 2).obj.nonvanishingLocus x ⊓ (M.objTensorPow (k+2)).obj.nonvanishingLocus w :=
      (Scheme.Modules.nonvanishingLocus_hom_app (TauCeti.tensorPowAddIso M.obj 2 (k+2))
        (tmulRight (M.objTensorPow 2).obj w x)).trans
          (Scheme.Modules.nonvanishingLocus_tmulRight x w)
    have hTop : O ⁻¹ᵁ (M.objTensorPow (k+4)).obj.nonvanishingLocus w' = ⊤ := by
      rw [hLoc,Scheme.Hom.preimage_inf,hx,hw,inf_top_eq]
    refine ⟨w',hTop,MvPolynomial.X 0 * F,?_⟩
    exact (map_mul E _ _).trans
      ((congrArg₂ (fun a b : Γ(D,M.obj.nonvanishingLocus z) => a*b) hX hF).trans
        (actual_native_conormal_power_ratio_product M z 2 (k+2) (by decide) (by omega) x w).symm)

end
end EPI.NativeConormalRatio
