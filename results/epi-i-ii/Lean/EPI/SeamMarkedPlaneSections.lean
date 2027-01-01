import EPI.SeamProperResult
import Mathlib.AlgebraicGeometry.Noetherian

/-! The marked sections as actual closed immersions into the smooth proper projective plane. -/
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
abbrev Plane (R : Type u) [CommRing R] := ProjCoordinates.space R 2

abbrev base (R : Type u) [CommRing R] : Plane R ⟶ SpecOf R := ProjCoordinates.ground R 2

abbrev front (R : Type u) [CommRing R] : SpecOf (MvPolynomial (Fin 2) R) ⟶ Plane R :=
  inclusion R (0 : Fin 3)

def atMark (w : Fin 2 → R) : SpecOf R ⟶ SpecOf (MvPolynomial (Fin 2) R) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval w))

def markedPoint (w : Fin 2 → R) : SpecOf R ⟶ Plane R := atMark w ≫ front R

theorem plane_smooth (R : Type u) [CommRing R] : SmoothOfRelativeDimension 2 (base R) :=
  ProperBridge.smooth_space R 2

theorem plane_proper (R : Type u) [CommRing R] : IsProper (base R) :=
  ProjCoordinates.proper R 2

theorem to_base (w : Fin 2 → R) : markedPoint w ≫ base R = 𝟙 _ := by
  rw [markedPoint,front,base,Category.assoc,inclusion_base,atMark,Copies.projection,
    ← Spec.map_comp,← CommRingCat.ofHom_comp]
  have e : (MvPolynomial.eval w).comp (algebraMap R (MvPolynomial (Fin 2) R)) = RingHom.id R :=
    RingHom.ext (fun a => by change MvPolynomial.eval w (C a) = a; simp)
  rw [e,CommRingCat.ofHom_id,Spec.map_id]

instance closed_point (w : Fin 2 → R) : IsClosedImmersion (markedPoint w) := by
  have : IsClosedImmersion (markedPoint w ≫ base R) := by rw [to_base];infer_instance
  exact IsClosedImmersion.of_comp (markedPoint w) (base R)

end
end EPI.Incidence.Coble.ProjectiveMarks
