import V04PointJetMarkedLocalProduct
import BiranIIReesProjPrincipalBaseChange

namespace PlanarI.V04.PointJet
open MvPolynomial AlgebraicGeometry CategoryTheory Limits
open BiranII
noncomputable section

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- The actual affine blow-up center: the single product of all marked
point ideals, not a list of independently created marked charts. -/
def markedCenterIdeal (a : ι → Fin 2 → F) : Ideal (MvPolynomial (Fin 2) F) :=
  markedFatPointIdeal a (fun _ => 1)

abbrev markedCenterBlowup (a : ι → Fin 2 → F) : Scheme :=
  Proj (ReesG (markedCenterIdeal a))

/-- A principal base open of the actual marked blow-up simultaneously restricts
all weighted ideals to the chosen point and is an actual Rees-Proj pullback. -/
theorem markedCenterBlowup_on_separated_principal (a : ι → Fin 2 → F)
    (ha : Function.Injective a) (t : ι) :
    ∃ g : MvPolynomial (Fin 2) F, g ∉ pointIdeal (a t) ∧
      (∀ n : ι → ℕ,
        (markedFatPointIdeal a n).map (algebraMap _ (Localization.Away g)) =
          ((pointIdeal (a t)).map (algebraMap _ (Localization.Away g))) ^ n t) ∧
      (markedCenterIdeal a).map (algebraMap _ (Localization.Away g)) =
        (pointIdeal (a t)).map (algebraMap _ (Localization.Away g)) ∧
      IsPullback
        (reesCoefficientProjMap (markedCenterIdeal a) (algebraMap _ (Localization.Away g)))
        (reesProjToBaseSpec (affineChartChangeIdeal (markedCenterIdeal a) g))
        (reesProjToBaseSpec (markedCenterIdeal a))
        (Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (Fin 2) F) (Localization.Away g)))) := by
  obtain ⟨g,hg,hsep⟩ := markedPointSeparator a ha t
  have hne : g ≠ 0 := by
    intro h
    exact hg (h.symm ▸ (pointIdeal (a t)).zero_mem)
  have hp := fun (n : ι → ℕ) => map_markedFatPointIdeal_on_separator a n t g hsep
  refine ⟨g,hg,hp,?_, reesProjPrincipalBaseChange_isPullback (markedCenterIdeal a) g hne⟩
  exact (hp (fun _ => 1)).trans (pow_one _)

/-- Identifying equal actual center ideals changes neither the Rees construction
nor its structural map over the coefficient base. -/
theorem reesProjection_transport_of_ideal_eq {R : Type*} [CommRing R]
    (I J : Ideal R) (h : I = J) :
    (eqToHom (congrArg (fun K : Ideal R => Proj (ReesG K)) h)) ≫ reesProjToBaseSpec J =
      reesProjToBaseSpec I := by
  subst J
  simp

end
end PlanarI.V04.PointJet
