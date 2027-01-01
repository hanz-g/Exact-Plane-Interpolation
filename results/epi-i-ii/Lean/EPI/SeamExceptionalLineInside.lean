import EPI.SeamExceptionalLineZero

/-! The affine line remains a closed immersion on the actual chart and lies exactly over the chosen mark. -/
namespace EPI.Incidence.Coble.ExceptionalLine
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
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
variable (L : ProjectiveMarks.Window W j) (i : Fin 2)
def inside : SpecOf (Linear R) ⟶ SpecOf (RingOf L i) :=
  IsOpenImmersion.lift (within L i) (zeroLine R) (included L i)

theorem inside_within : inside L i ≫ within L i = zeroLine R :=
  IsOpenImmersion.lift_fac _ _ _

instance inside_closed : IsClosedImmersion (inside L i) := by
  have : IsClosedImmersion (inside L i ≫ within L i) := by
    rw [inside_within]
    infer_instance
  exact IsClosedImmersion.of_comp _ (within L i)

theorem inside_ideal : (inside L i).ker = sheaf (Ideal.span {radius L i}) := by
  have : IsClosedImmersion (inside L i ≫ within L i) := by
    rw [inside_within]
    infer_instance
  rw [← pull_kernel (inside L i) (within L i),inside_within,zero_ideal,within,
    pull_spec,Ideal.map_span,Set.image_singleton]
  rfl

theorem inside_over (d : Separated W) :
    inside L i ≫ entry d L i ≫ down W =
      Copies.projection R (Linear R) ≫ markedPoint (W j) := by
  rw [entry_down,← Category.assoc,inside_within,← Category.assoc,zero_constant,
    Category.assoc,markedPoint]

theorem inside_base (d : Separated W) :
    inside L i ≫ entry d L i ≫ BlowCenter.family W = Copies.projection R (Linear R) := by
  rw [BlowCenter.family,← Category.assoc,← Category.assoc,Category.assoc (inside L i),
    inside_over,Category.assoc,to_base,Category.comp_id]

end
end EPI.Incidence.Coble.ExceptionalLine
