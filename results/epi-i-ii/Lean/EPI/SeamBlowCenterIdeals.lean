import EPI.SeamBlowCenterSurface
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The entire ideal sheaf restricted to each window is the pullback of a single ordinary marked ideal. -/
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
def sheaf (I : Ideal R) : (SpecOf R).IdealSheafData :=
  ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)

theorem pull_spec (I : Ideal R) (σ : R →+* S) :
    (sheaf I).comap (Spec.map (CommRingCat.ofHom σ)) = sheaf (I.map σ) :=
  comap_ofIdealTop_map_ΓSpecIso_inv (CommRingCat.ofHom σ) I

theorem front_formula (d : Separated W) :
    (centre W).comap (front R) = sheaf (RingHom.ker (readings W)) := by
  rw [on_front d,collected,Scheme.Hom.ker_Spec_map]
  rfl

theorem point_formula (w : Fin 2 → R) : (atMark w).ker = sheaf (generators w) := by
  rw [atMark,Scheme.Hom.ker_Spec_map,← generators_eq]
  rfl

def radialIdeal (L : ProjectiveMarks.Window W j) : Ideal (LocalRing L) :=
  (generators (W j)).map (localMap L)

theorem window_formula (d : Separated W) (L : ProjectiveMarks.Window W j) :
    (centre W).comap (around L) = sheaf (radialIdeal L) := by
  rw [around,comap_comp,front_formula d,basic,pull_spec,radialIdeal]
  congr 1
  exact restrict_ideal L _ (IsLocalization.Away.algebraMap_isUnit L.mask)

theorem single_formula (d : Separated W) (L : ProjectiveMarks.Window W j) :
    (atMark (W j)).ker.comap (basic L) = (centre W).comap (around L) := by
  rw [window_formula d,point_formula,basic,pull_spec]
  rfl

end
end EPI.Incidence.Coble.BlowCenter
