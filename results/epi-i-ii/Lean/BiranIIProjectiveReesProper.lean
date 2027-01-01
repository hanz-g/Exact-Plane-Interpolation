import BiranIIProjectiveRees
import BiranIIProjectiveAllWeights

/-! When the base ring need not be noetherian, use properness
of the marked projection and the specific ample exceptional ideal. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
variable {R S T C : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing C]
  {X Y Z B : Scheme.{u}}

theorem Projective.gluedProper {p : X ⟶ Spec (.of R)}
    (h : Projective p) (I : X.IdealSheafData) {f : Y ⟶ X} [IsProper f]
    (e : ∃ i : Y ≅ I.blowup, i.hom ≫ I.blowupToBase = f) : Projective (f ≫ p) := by
  obtain ⟨i,hi⟩ := e
  have _ : IsProper I.blowupToBase := by
    rw [← (i.inv_comp_eq.mpr hi.symm)]
    infer_instance
  rw [← hi,Category.assoc]
  exact (h.blowup I).iso i

theorem Projective.onFormal {p : X ⟶ Spec (.of R)}
    (h : Projective p) (g : Spec (.of S) ⟶ Spec (.of R)) (j : B ⟶ Spec (.of S))
    (e : B ≅ Spec (.of C)) (J : (pullback (pullback.snd p g) j).IdealSheafData)
    {f : Z ⟶ pullback (pullback.snd p g) j} [IsProper f]
    (a : ∃ i : Z ≅ J.blowup, i.hom ≫ J.blowupToBase = f) (l : Spec (.of T) ⟶ B) :
    Projective (pullback.snd (f ≫ pullback.snd (pullback.snd p g) j) l) := by
  have t := ((h.onChart g j e).gluedProper J a).unassoc
  exact Projective.changed (e := e) t l

end
end BiranII.ExplicitProjectivity
