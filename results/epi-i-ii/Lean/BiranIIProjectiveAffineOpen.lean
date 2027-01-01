import BiranIIProjectiveStructureMaps
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian

/-! A second centre on an affine parameter open. Neither the open
immersion nor an arbitrary proper morphism is assumed projective. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
variable {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
  {X Y Z B : Scheme.{u}}

theorem Projective.locallyNoetherian [IsNoetherianRing R] {p : X ⟶ Spec (.of R)}
    (h : Projective p) : IsLocallyNoetherian X := by
  let _ : X.Over (Spec (.of R)) := ⟨p⟩
  have _ : X.IsProjectiveOver R := h
  exact LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))

/-- A base square followed by change to an affine parameter space. -/
theorem Projective.onChart {p : X ⟶ Spec (.of R)} (h : Projective p)
    (g : Spec (.of S) ⟶ Spec (.of R)) (j : B ⟶ Spec (.of S)) (e : B ≅ Spec (.of C)) :
    Projective (pullback.snd (pullback.snd p g) j ≫ e.hom) :=
  h.toAffine ((IsPullback.of_hasPullback _ j).paste_horiz (IsPullback.of_hasPullback p g)) e

theorem Projective.onChart_noetherian [IsNoetherianRing R] {p : X ⟶ Spec (.of R)}
    (h : Projective p) (g : Spec (.of S) ⟶ Spec (.of R)) (j : B ⟶ Spec (.of S))
    [LocallyOfFiniteType (j ≫ g)] (e : B ≅ Spec (.of C)) :
    IsLocallyNoetherian (pullback (pullback.snd p g) j) := by
  have _ : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian (j ≫ g)
  have _ : IsLocallyNoetherian (Spec (.of C)) := LocallyOfFiniteType.isLocallyNoetherian e.inv
  let q := pullback.snd (pullback.snd p g) j ≫ e.hom
  let _ : (pullback (pullback.snd p g) j).Over (Spec (.of C)) := ⟨q⟩
  have _ : (pullback (pullback.snd p g) j).IsProjectiveOver C := h.onChart g j e
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback (pullback.snd p g) j ↘ Spec (.of C))

/-- Keep the literal composite structural morphism on the formal pullback. -/
theorem Projective.composite {p : X ⟶ B} {e : B ≅ Spec (.of R)} {f : Y ⟶ X}
    (h : Projective (f ≫ p ≫ e.hom)) (l : Spec (.of S) ⟶ B) :
    Projective (pullback.snd f (pullback.fst p l) ≫ pullback.snd p l) := by
  rw [← Category.assoc] at h
  exact Projective.fromAffine (e := e) h
    ((IsPullback.of_hasPullback f _).paste_vert (IsPullback.of_hasPullback p l))

end
end BiranII.ExplicitProjectivity
