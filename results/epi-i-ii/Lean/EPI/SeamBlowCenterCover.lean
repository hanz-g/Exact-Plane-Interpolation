import EPI.SeamBlowCenterNeighborhood
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! The unchanged complement and the ten window blowups cover the whole surface. Different windows intersect away from all exceptional divisors. -/
namespace EPI.Incidence.Coble.BlowCenter
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {X Y Z : Scheme.{u}} {j k : Ten}
theorem iso_outside (W : Ten → Fin 2 → R) : IsIso (down W ∣_ outside W) :=
  (centre W).isIso_blowupToBase_restrict_compl_support

def plain (W : Ten → Fin 2 → R) : (outside W).toScheme ⟶ Surface W := by
  have := iso_outside W
  exact inv (down W ∣_ outside W) ≫ (down W ⁻¹ᵁ outside W).ι

instance plain_open (W : Ten → Fin 2 → R) : IsOpenImmersion (plain W) := by
  have := iso_outside W
  unfold plain
  infer_instance

theorem plain_down (W : Ten → Fin 2 → R) :
    plain W ≫ down W = (outside W).ι := by
  have := iso_outside W
  rw [plain,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]

theorem plain_range (W : Ten → Fin 2 → R) :
    (plain W).opensRange = down W ⁻¹ᵁ outside W := by
  have := iso_outside W
  unfold plain
  rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Opens.opensRange_ι]

theorem plain_smooth (W : Ten → Fin 2 → R) :
    SmoothOfRelativeDimension 2 (plain W ≫ family W) := by
  rw [family,← Category.assoc,plain_down]
  have := plane_smooth R
  exact inferInstanceAs (SmoothOfRelativeDimension (0+2) ((outside W).ι ≫ base R))

theorem cover_surface (d : Separated W) (L : Neighborhoods W) (x : Surface W) :
    x ∈ Set.range (plain W) ∨ ∃ j, x ∈ Set.range (upstairs d (L j)) := by
  rcases cover_plane d L (down W x) with h|⟨j,h⟩
  · left
    change x ∈ (plain W).opensRange
    rw [plain_range]
    exact h
  exact .inr ⟨j,by rw [upstairs_range];exact h⟩

theorem overlaps (d : Separated W) (L : ProjectiveMarks.Window W j)
    (M : ProjectiveMarks.Window W k) (t : j ≠ k) :
    Set.range (upstairs d L) ∩ Set.range (upstairs d M) ⊆ Set.range (plain W) := by
  rw [upstairs_range,upstairs_range]
  intro x b
  change x ∈ (plain W).opensRange
  rw [plain_range]
  exact cross_outside d L M t b

end
end EPI.Incidence.Coble.BlowCenter
