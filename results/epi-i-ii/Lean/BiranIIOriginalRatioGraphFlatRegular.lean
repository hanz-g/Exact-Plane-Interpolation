import BiranIIOriginalTauRatioGraphPowers
import BiranIIOriginalTauFlatPowerTransfer

/-! The regular scalar on the original ratio graph survives each power
quotient on the actual flat affine chart. The closed τ=0 cut is not used here. -/
namespace BiranII.OriginalRatioGraphFlatRegular
set_option autoImplicit false
noncomputable section
universe u
variable {S B : Type u} [CommRing S] [CommRing B]

open BiranII.OriginalTauRatioGraphPowers BiranII.OriginalTauFlatPowerTransfer

theorem actual_ratio_graph_power_parameter_regular_after_flat_map
    (φ : MvPolynomial (Fin 2) S →+* B)
    (flat : let _ : Algebra (MvPolynomial (Fin 2) S) B := φ.toAlgebra
            Module.Flat (MvPolynomial (Fin 2) S) B)
    (q : Fin 2 → S) (τ : S) (hτ : IsLeftRegular τ) (n : ℕ) :
    IsLeftRegular (Ideal.Quotient.mk (((RingHom.ker (MvPolynomial.eval q)).map φ)^n)
      (φ (MvPolynomial.C τ))) := by
  let P := MvPolynomial (Fin 2) S
  let K : Ideal P := RingHom.ker (MvPolynomial.eval q)
  let _ : Algebra P B := φ.toAlgebra
  let _ : Module.Flat P B := flat
  have h : IsLeftRegular (Ideal.Quotient.mk (K^n) (MvPolynomial.C τ)) :=
    ratio_graph_power_regular S q n τ hτ
  exact flat_extension_each_power_scalar_regular B K n (MvPolynomial.C τ) h

end
end BiranII.OriginalRatioGraphFlatRegular
