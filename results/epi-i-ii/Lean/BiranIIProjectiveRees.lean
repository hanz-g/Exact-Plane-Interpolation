import BiranIIProjectiveAffineOpen
import TauCeti.AlgebraicGeometry.Blowup.Ample

/-! Projectivity of the very same glued Rees schemes via their
identifications over the original centres. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
variable {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
  {X Y Z B : Scheme.{u}}

theorem Projective.blowup {p : X ⟶ Spec (.of R)}
    (h : Projective p) (I : X.IdealSheafData) [IsProper I.blowupToBase] :
    Projective (I.blowupToBase ≫ p) := by
  let _ : X.Over (Spec (.of R)) := ⟨p⟩
  have _ : X.IsProjectiveOver R := h
  let _ : I.blowup.Over (Spec (.of R)) := ⟨I.blowupToBase ≫ p⟩
  have _ : I.blowupToBase.IsOver (Spec (.of R)) := ⟨rfl⟩
  exact I.isProjectiveOver_blowup R

theorem Projective.glued {p : X ⟶ Spec (.of R)}
    (h : Projective p) [IsLocallyNoetherian X] (I : X.IdealSheafData) {f : Y ⟶ X}
    (e : ∃ i : Y ≅ I.blowup, i.hom ≫ I.blowupToBase = f) :
    Projective (f ≫ p) := by
  obtain ⟨i,rfl⟩ := e
  rw [Category.assoc]
  exact (h.blowup I).iso i

theorem Projective.first [IsNoetherianRing S] {p : X ⟶ Spec (.of R)}
    (h : Projective p) (g : Spec (.of S) ⟶ Spec (.of R))
    (I : (pullback p g).IdealSheafData) {f : Z ⟶ pullback p g}
    (e : ∃ i : Z ≅ I.blowup, i.hom ≫ I.blowupToBase = f) :
    Projective (f ≫ pullback.snd p g) := by
  have _ := (h.pull g).locallyNoetherian
  exact (h.pull g).glued I e

theorem Projective.second [IsNoetherianRing R] {p : X ⟶ Spec (.of R)}
    (h : Projective p) (g : Spec (.of S) ⟶ Spec (.of R)) (j : B ⟶ Spec (.of S))
    [LocallyOfFiniteType (j ≫ g)] (e : B ≅ Spec (.of C))
    (J : (pullback (pullback.snd p g) j).IdealSheafData) {f : Z ⟶ pullback (pullback.snd p g) j}
    (a : ∃ i : Z ≅ J.blowup, i.hom ≫ J.blowupToBase = f) :
    Projective (f ≫ pullback.snd (pullback.snd p g) j ≫ e.hom) := by
  have _ := h.onChart_noetherian g j e
  exact (h.onChart g j e).glued J a

end
end BiranII.ExplicitProjectivity
