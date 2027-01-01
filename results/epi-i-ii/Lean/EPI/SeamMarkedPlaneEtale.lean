import EPI.SeamMarkedPlaneWindow

/-! The union projects as a split finite étale scheme of degree ten over the base. -/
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
theorem centre_base (W : Ten → Fin 2 → R) :
    marks W ≫ base R = Copies.projection R (Ten → R) := by
  rw [marks,front,base,Category.assoc,inclusion_base,collected,Copies.projection,
    ← Spec.map_comp,← CommRingCat.ofHom_comp]
  have e : (readings W).comp (algebraMap R (Polys R)) = algebraMap R (Ten → R) :=
    RingHom.ext (fun x => funext fun j => show MvPolynomial.eval (W j) (C x) = x by simp)
  rw [e]
  rfl

theorem centre_finite (W : Ten → Fin 2 → R) : IsFinite (marks W ≫ base R) := by
  rw [centre_base,Copies.projection,IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance component_open (R : Type u) [CommRing R] (j : Ten) :
    IsOpenImmersion (component R j) := by
  unfold component sectionOf
  infer_instance

def components (R : Type u) [CommRing R] : (SpecOf (Ten → R)).OpenCover :=
  Scheme.Cover.mkOfCovers Ten (fun _ => SpecOf R) (component R)
    (fun z => components_cover z) (component_open R)

set_option backward.isDefEq.respectTransparency false in
theorem centre_etale (W : Ten → Fin 2 → R) : Etale (marks W ≫ base R) := by
  apply IsZariskiLocalAtSource.of_openCover (P:=@Etale) (components R)
  intro j
  change Etale (component R j ≫ marks W ≫ base R)
  rw [← Category.assoc,on_mark,to_base]
  infer_instance

end
end EPI.Incidence.Coble.ProjectiveMarks
