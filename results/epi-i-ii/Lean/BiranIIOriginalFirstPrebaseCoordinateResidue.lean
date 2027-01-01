import BiranIIOriginalFirstPrebaseCoordinateCoeff

/-! The actual marked residue of the original extent of coefficients
is constant coefficient in all three original coordinates. -/
namespace BiranII.OriginalFirstPrebaseCoordinateResidue
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalFirstPrebaseCoordinateCoeff
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) (p : Spec (CommRingCat.of k) ⟶ Y)
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (hp : Set.range p ⊆ Set.range v)
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (hpk : p ≫ π = 𝟙 (Spec (CommRingCat.of k)))
local notation "ρ" => (originalSurfaceAffinePointCoeff
  (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk))


theorem actual_original_first_prebase_coordinate_residue_at_label
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) :
    (Polynomial.eval₂RingHom (AlgHom.toRingHom ρ) (0 : k)).comp
      (originalFirstPrebaseCoordinateCoeff coord) =
      (MvPolynomial.constantCoeff : MvPolynomial (Option (Fin 2)) k →+* k) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    have hc : originalFirstPrebaseCoordinateCoeff coord (MvPolynomial.C b) =
        Polynomial.C (algebraMap k A b) := by
      change Polynomial.map (AlgHom.toRingHom coord)
        (MvPolynomial.optionEquivLeft k (Fin 2) (MvPolynomial.C b)) =
        Polynomial.C (algebraMap k A b)
      rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C]
      exact congrArg (fun y : A => Polynomial.C y) (AlgHom.commutes coord b)
    simp only [RingHom.comp_apply, hc, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      MvPolynomial.constantCoeff_C]
    exact AlgHom.commutes ρ b
  · intro j
    cases j with
    | none =>
        simp only [RingHom.comp_apply, actual_original_first_prebase_coordinate_parameter,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, MvPolynomial.constantCoeff_X]
    | some a =>
        have ha : (ρ) (coord (MvPolynomial.X a)) = 0 := by
          apply (RingHom.mem_ker (f := AlgHom.toRingHom ρ)).mp
          rw [hKer]
          exact Ideal.subset_span ⟨a, rfl⟩
        simp only [RingHom.comp_apply, actual_original_first_prebase_coordinate_axis,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.constantCoeff_X]
        exact ha

end
end BiranII.OriginalFirstPrebaseCoordinateResidue
