import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange

/-! Projectivity through actual base squares over an affine scheme.
The structural map is retained, including along composite squares. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
variable {R S : Type u} [CommRing R] [CommRing S]
  {X Y Z B : Scheme.{u}}
/-- Projectivity for the indicated structure map, without a chosen instance. -/
def Projective (p : X ⟶ Spec (.of R)) : Prop :=
  let _ : X.Over (Spec (.of R)) := ⟨p⟩
  X.IsProjectiveOver R

variable {p : X ⟶ Spec (.of R)}

theorem Projective.iso (h : Projective p) (e : Y ≅ X) : Projective (e.hom ≫ p) := by
  let _ : X.Over (Spec (.of R)) := ⟨p⟩
  let _ : Y.Over (Spec (.of R)) := ⟨e.hom ≫ p⟩
  have _ : X.IsProjectiveOver R := h
  have _ : e.hom.IsOver (Spec (.of R)) := ⟨rfl⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R e.hom

theorem Projective.change (h : Projective p) {f : Y ⟶ X}
    {q : Y ⟶ Spec (.of S)} {g : Spec (.of S) ⟶ Spec (.of R)}
    (w : IsPullback f q p g) : Projective q := by
  let _ : Algebra R S := (Spec.preimage g).hom.toAlgebra
  let _ : X.Over (Spec (.of R)) := ⟨p⟩
  let _ : Y.Over (Spec (.of S)) := ⟨q⟩
  have _ : X.IsProjectiveOver R := h
  refine Scheme.IsProjectiveOver.of_isPullback (R := R) (S := S) (π := f) ?_
  change IsPullback f q p (Spec.map (Spec.preimage g))
  rwa [Spec.map_preimage]

theorem Projective.pull (h : Projective p) (g : Spec (.of S) ⟶ Spec (.of R)) :
    Projective (pullback.snd p g) :=
  h.change (IsPullback.of_hasPullback p g)

theorem Projective.toAffine (h : Projective p) {f : Y ⟶ X}
    {q : Y ⟶ B} {g : B ⟶ Spec (.of R)} (w : IsPullback f q p g)
    (e : B ≅ Spec (.of S)) : Projective (q ≫ e.hom) := by
  have s : IsPullback g e.hom (𝟙 _) (e.inv ≫ g) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  have a := w.paste_vert s
  rw [Category.comp_id] at a
  exact h.change a

theorem Projective.fromAffine {r : X ⟶ B} {e : B ≅ Spec (.of R)}
    (h : Projective (r ≫ e.hom)) {f : Y ⟶ X} {q : Y ⟶ Spec (.of S)}
    {g : Spec (.of S) ⟶ B} (w : IsPullback f q r g) : Projective q := by
  have s : IsPullback g (𝟙 _) e.hom (g ≫ e.hom) := IsPullback.of_vert_isIso ⟨by simp⟩
  have a := w.paste_vert s
  rw [Category.comp_id] at a
  exact h.change a

end
end BiranII.ExplicitProjectivity
