import BiranIIOriginalPointedOriginLocalizedKernel

namespace BiranII.OriginalPrunedOriginCoordinateSpan
open AlgebraicGeometry
open BiranII.OriginalPointedOriginQuotient BiranII.OriginalPointedOriginLocalizedKernel
set_option autoImplicit false
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (coord : MvPolynomial (Fin 2) k →ₐ[k] A) (rho : A →ₐ[k] k)

theorem actual_pruned_origin_ker_eq_coordinate_span
    (d : A) (hd : rho d = 1)
    (hk : RingHom.ker (selectedPrunedResidue rho d hd).toRingHom =
      (selectedOriginIdeal coord).map (algebraMap A (Localization.Away d))) :
    RingHom.ker (selectedPrunedResidue rho d hd).toRingHom =
      Ideal.span (Set.range fun i : Fin 2 =>
        algebraMap A (Localization.Away d) (coord (MvPolynomial.X i))) := by
  let a : A →+* Localization.Away d := algebraMap A (Localization.Away d)
  have hImg : a '' Set.range (fun i : Fin 2 => coord (MvPolynomial.X i)) =
      Set.range (fun i : Fin 2 => a (coord (MvPolynomial.X i))) := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨coord (MvPolynomial.X i), ⟨i, rfl⟩, rfl⟩
  calc
    _ = (selectedOriginIdeal coord).map a := hk
    _ = Ideal.span (a '' Set.range (fun i : Fin 2 => coord (MvPolynomial.X i))) :=
      Ideal.map_span a _
    _ = _ := congrArg Ideal.span hImg

variable [Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))]

theorem actual_pruned_origin_coordinate_span_exists
    (atOrigin : ∀ i : Fin 2, rho (coord (MvPolynomial.X i)) = 0) :
    ∃ (d : A) (hd : rho d = 1),
      RingHom.ker (selectedPrunedResidue rho d hd).toRingHom =
        Ideal.span (Set.range fun i : Fin 2 =>
          algebraMap A (Localization.Away d) (coord (MvPolynomial.X i))) := by
  obtain ⟨d, hd, hk⟩ := actual_pruned_origin_residue_kernel coord rho atOrigin
  exact ⟨d, hd, actual_pruned_origin_ker_eq_coordinate_span coord rho d hd hk⟩

end
end BiranII.OriginalPrunedOriginCoordinateSpan
