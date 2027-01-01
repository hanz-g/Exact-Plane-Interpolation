import EPI.SeamExceptionalWeightWindows

/-! Compare ideals on the radial cover and obtain relative Cartier for every individual exceptional. -/
namespace EPI.Incidence.Coble.ExceptionalWeight
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
theorem equal_locally {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : ∀ x : X, ∃ (T : Scheme.{u}) (g : T ⟶ X) (_ : IsOpenImmersion g),
      x ∈ Set.range g ∧ I.comap g = J.comap g) : I = J := by
  choose T g op cover eq using h
  let U : X.OpenCover.{u} :=
    Scheme.Cover.mkOfCovers X T g (fun x => ⟨x,cover x⟩) op
  exact ext_of_comap_openCover U (fun x => eq x)

theorem compare (d : Separated W) {I J : (Surface W).IdealSheafData}
    (p : I.comap (plain W) = J.comap (plain W))
    (t : ∀ (j : Ten) (L : ProjectiveMarks.Window W j) (i : Fin 2),
      I.comap (entry d L i) = J.comap (entry d L i)) :
    I = J := by
  apply equal_locally
  intro x
  rcases covering d (chooseAll d) x with h|⟨j,i,h⟩
  · exact ⟨_,plain W,plain_open W,h,p⟩
  exact ⟨_,entry d (chooseAll d j) i,entry_open ..,h,t j _ i⟩

theorem one_component (d : Separated W) (j : Ten) :
    (point W j).IsRelativeEffectiveCartier (family W) := by
  apply RelativeCurve.by_charts
  intro x
  rcases covering d (chooseAll d) x with h|⟨l,i,h⟩
  · refine ⟨_,plain W,plain_open W,h,?_⟩
    rw [off d,one_eq_top]
    exact isRelativeEffectiveCartier_top _
  refine ⟨_,entry d (chooseAll d l) i,entry_open ..,h,?_⟩
  by_cases t : j = l
  · subst l
    rw [same]
    exact (ExceptionalLine.relative d).comap_of_flat _
  rw [other d _ i t,one_eq_top]
  exact isRelativeEffectiveCartier_top _

end
end EPI.Incidence.Coble.ExceptionalWeight
