import EPI.SeamMarkedPlaneArc

/-! Restriction along an arbitrary coefficient map, and local noetherianity over the arc. -/
namespace EPI.Incidence.Coble.ProjectiveMarks
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
def pointOver (σ : R →+* S) (v : Fin 2 → S) : SpecOf S ⟶ Plane R :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom σ v)) ≫ front R

theorem pull_section (σ : R →+* S) (w : Fin 2 → R) :
    Spec.map (CommRingCat.ofHom σ) ≫ markedPoint w = pointOver σ (σ ∘ w) := by
  rw [markedPoint,atMark,pointOver,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have p : σ.comp (MvPolynomial.eval w) = MvPolynomial.eval₂Hom σ (σ ∘ w) := by
    ext <;> simp
  rw [p]

theorem over_base (σ : R →+* S) (w : Fin 2 → S) :
    pointOver σ w ≫ base R = Spec.map (CommRingCat.ofHom σ) := by
  rw [pointOver,front,base,Category.assoc,inclusion_base,Copies.projection,← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have p : (MvPolynomial.eval₂Hom σ w).comp (algebraMap R (MvPolynomial (Fin 2) R)) = σ :=
    RingHom.ext (fun a => MvPolynomial.eval₂Hom_C _ _ _)
  rw [p]

theorem plane_noetherian (R : Type u) [CommRing R] [IsNoetherianRing R] :
    IsLocallyNoetherian (Plane R) := by
  have := plane_proper R
  exact LocallyOfFiniteType.isLocallyNoetherian (base R)

end
end EPI.Incidence.Coble.ProjectiveMarks
