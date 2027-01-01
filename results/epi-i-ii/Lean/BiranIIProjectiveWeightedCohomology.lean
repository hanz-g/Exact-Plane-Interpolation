import BiranIIProjectiveWeightedSheaf

/-! Finite generation in all degrees, directly on the composite pullback.
The horizontal and vertical ideals are arbitrary. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
variable {R S : Type u} [CommRing R] [CommRing S]
  {Y Z X B : Scheme.{u}} {p : X ⟶ B} {e : B ≅ Spec (.of R)}

theorem Projective.onSource (h : Projective (p ≫ e.hom)) [IsLocallyNoetherian B] :
    IsLocallyNoetherian X := by
  have _ : IsLocallyNoetherian (Spec (.of R)) := LocallyOfFiniteType.isLocallyNoetherian e.inv
  let _ : X.Over (Spec (.of R)) := ⟨p ≫ e.hom⟩
  have _ : X.IsProjectiveOver R := h
  exact LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))

theorem Projective.changed (h : Projective (p ≫ e.hom)) (l : Spec (.of S) ⟶ B) :
    Projective (pullback.snd p l) :=
  h.fromAffine (IsPullback.of_hasPullback p l)

theorem Projective.weighted [IsNoetherianRing S] (h : Projective (p ≫ e.hom))
    [IsLocallyNoetherian B] [IsLocallyNoetherian Z]
    (l : Spec (.of S) ⟶ B) (f : X ⟶ Y) (g : X ⟶ Z)
    (D : Y.Modules) [D.IsQuasicoherent] [D.IsFiniteType]
    (I : X.IdealSheafData) (J : Z.IdealSheafData) :
    let _ : (pullback p l).Over (Spec (.of S)) := ⟨pullback.snd p l⟩
    let L := siteTensor ((Scheme.Modules.pullback f).obj D)
      (siteTensor I.sheaf ((Scheme.Modules.pullback g).obj J.sheaf))
    ∀ q : ℕ, Module.Finite S (Cohomology ((Scheme.Modules.pullback (pullback.fst p l)).obj L) q) := by
  have _ : IsLocallyNoetherian X := h.onSource
  obtain ⟨qc,ft⟩ := weighted_finite f g D I J
  let M := siteTensor ((Scheme.Modules.pullback f).obj D)
    (siteTensor I.sheaf ((Scheme.Modules.pullback g).obj J.sheaf))
  obtain ⟨q,f'⟩ := pull_finite (pullback.fst p l) M
  exact (h.changed l).finite _

end
end BiranII.ExplicitProjectivity
