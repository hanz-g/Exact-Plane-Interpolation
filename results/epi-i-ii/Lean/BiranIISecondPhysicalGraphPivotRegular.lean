import BiranIIOriginalTauRatioGraphPowers
import BiranIIOriginalTauFlatPowerTransfer
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RingHom.Flat

/-! The actual weighted horizontal frame needs the translated graph pivot
to remain regular after the same physical parameter cut. This uses flatness
of the selected graph coefficient map, never flatness of the parameter cut. -/
namespace BiranII.SecondPhysicalGraphPivotRegular
open BiranII.OriginalTauRatioGraphPowers BiranII.OriginalTauFlatPowerTransfer
set_option autoImplicit false
noncomputable section
universe u

private theorem regular_ringEquiv
    {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (a : A)
    (h : IsLeftRegular a) : IsLeftRegular (e a) := by
  intro x y hxy
  apply e.symm.injective
  apply h
  change e a * x = e a * y at hxy
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm hxy

theorem second_original_translated_graph_pivot_regular
    (C : Type u) [CommRing C] (q : Fin 2 → C) (a : Fin 2) :
    IsLeftRegular (MvPolynomial.X a - MvPolynomial.C (q a)) := by
  rw [← ratio_origin_to_graph_X C q a]
  exact regular_ringEquiv (ratioOriginToGraph C q) (MvPolynomial.X a) MvPolynomial.isRegular_X.left

theorem second_original_translated_graph_pivot_regular_mod_parameter
    (C : Type u) [CommRing C] (τ : C) (q : Fin 2 → C) (a : Fin 2) :
    let L : Ideal C := Ideal.span ({τ} : Set C)
    let P := MvPolynomial (Fin 2) C
    let I := L.map (MvPolynomial.C : C →+* P)
    IsLeftRegular (Ideal.Quotient.mk I (MvPolynomial.X a - MvPolynomial.C (q a))) := by
  intro L P I
  let e := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin 2) L
  let r : C →+* (C ⧸ L) := Ideal.Quotient.mk L
  have hX : e (MvPolynomial.X a) = Ideal.Quotient.mk I (MvPolynomial.X a) := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X a) = _
    rw [MvPolynomial.eval₂_X]
  have hC : e (MvPolynomial.C (r (q a))) = Ideal.Quotient.mk I (MvPolynomial.C (q a)) := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C (Ideal.Quotient.mk L (q a))) = _
    rw [MvPolynomial.eval₂_C, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  have h := regular_ringEquiv e.toRingEquiv
    (MvPolynomial.X a - MvPolynomial.C (r (q a)))
    (second_original_translated_graph_pivot_regular (C ⧸ L) (fun b => r (q b)) a)
  change IsLeftRegular (e (MvPolynomial.X a - MvPolynomial.C (r (q a)))) at h
  rw [map_sub, hX, hC] at h
  simpa only [map_sub] using h

theorem second_original_selected_graph_pivot_survives_physical_cut
    {C B : Type u} [CommRing C] [CommRing B]
    (cV : C →+* B) (φ : MvPolynomial (Fin 2) C →+* B)
    (hCoeff : φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = cV)
    (hFlat : φ.Flat) (τ : C) (q : Fin 2 → C) (a : Fin 2) :
    let JB : Ideal B := Ideal.span ({cV τ} : Set B)
    IsLeftRegular (Ideal.Quotient.mk JB (φ (MvPolynomial.X a - MvPolynomial.C (q a)))) := by
  intro JB
  let P := MvPolynomial (Fin 2) C
  let L : Ideal C := Ideal.span ({τ} : Set C)
  let I : Ideal P := L.map (MvPolynomial.C : C →+* P)
  let _ : Algebra P B := φ.toAlgebra
  have hFlat' : Module.Flat P B := hFlat
  let _ : Module.Flat P B := hFlat'
  have hI : I.map φ = JB := by
    change (L.map (MvPolynomial.C : C →+* P)).map φ = JB
    rw [Ideal.map_map, hCoeff]
    change (Ideal.span ({τ} : Set C)).map cV = _
    rw [Ideal.map_span, Set.image_singleton]
  have h := flat_extension_quotient_scalar_regular B I
    (MvPolynomial.X a - MvPolynomial.C (q a))
    (second_original_translated_graph_pivot_regular_mod_parameter C τ q a)
  change IsLeftRegular (Ideal.Quotient.mk (I.map φ)
    (φ (MvPolynomial.X a - MvPolynomial.C (q a)))) at h
  rw [hI] at h
  exact h

end
end BiranII.SecondPhysicalGraphPivotRegular
