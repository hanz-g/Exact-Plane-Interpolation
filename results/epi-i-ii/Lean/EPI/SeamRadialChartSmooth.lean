import EPI.SeamRadialChartEntry

/-! The open complement and twenty actual radial charts cover the ten point blowup, which is smooth of relative dimension two. -/
namespace EPI.Incidence.Coble.RadialChart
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
open TauCeti.AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
set_option backward.isDefEq.respectTransparency false in
theorem by_points {X Y : Scheme.{u}} {p : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource p] {f : X ⟶ Y}
    (h : ∀ x : X, ∃ Z : Scheme.{u}, ∃ g : Z ⟶ X,
      IsOpenImmersion g ∧ x ∈ Set.range g ∧ p (g ≫ f)) : p f := by
  choose Z g op cover localP using h
  let U : X.OpenCover.{u} :=
    Scheme.Cover.mkOfCovers X Z g (fun x => ⟨x,cover x⟩) op
  exact IsZariskiLocalAtSource.of_openCover (P:=p) U (fun x => localP x)

theorem covering (d : Separated W) (U : Neighborhoods W) (x : Surface W) :
    x ∈ Set.range (plain W) ∨ ∃ j i, x ∈ Set.range (entry d (U j) i) := by
  rcases cover_surface d U x with h|⟨j,y,rfl⟩
  · exact .inl h
  obtain ⟨i,z,t⟩ := directions (U j) y
  exact .inr ⟨j,i,z,congrArg (upstairs d (U j)) t⟩

set_option backward.isDefEq.respectTransparency false in
theorem surface_smooth (d : Separated W) :
    SmoothOfRelativeDimension 2 (BlowCenter.family W) := by
  apply by_points (p:=@SmoothOfRelativeDimension 2)
  intro x
  rcases covering d (chooseAll d) x with h|⟨j,i,h⟩
  · exact ⟨_,plain W,plain_open W,h,plain_smooth W⟩
  exact ⟨_,entry d (chooseAll d j) i,entry_open _ _ _,h,entry_smooth _ _ _⟩

end
end EPI.Incidence.Coble.RadialChart
