import EPI.SeamRelativeCurvePlane

/-! Both strict curves on the one marked blowup are relative effective Cartier divisors over the entire disc. -/
namespace EPI.Incidence.Coble.RelativeCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.MovingForm
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.PlaneOverlap
open EPIOneMarkedRees EPI.PolynomialJet Image

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
abbrev fastIdeal (V : Cover Y s) (W : Ten → Fin 2 → PowerSeries K) :=
  StrictCurve.transform W (MovingForm.fast V)
abbrev slowIdeal (V : Cover Y s) (W : Ten → Fin 2 → PowerSeries K) :=
  StrictCurve.transform W (MovingForm.slow V)

def Here (V : Cover Y s) (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2) :=
  Both ((fastIdeal V W).comap (entry d L i)) ((slowIdeal V W).comap (entry d L i))
    (entry d L i ≫ family W)

theorem near {D : NodeLocal.Expansion K 11} {E : NodeLocal.Expansion K 1}
    (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2)
    (a : StrictCurve.Pair V d L i D E) (t : SeamAffine.Two D E) : Here V d L i := by
  rw [Here,fastIdeal,slowIdeal,a.1,a.2,entry_family]
  exact (two t).pull _

theorem along_marks (a : StrictCurve.Global V W) (b : SeamAffine.GlobalCharts V)
    (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2) : Here V d L i := by
  rcases cases_index j with rfl|⟨r,rfl⟩
  · exact near d L i (a.first d L i) (b.first i)
  exact near d L i (a.old d r L i) (b.old r i)

theorem on_surface [CharZero K] [IsAlgClosed K] (a : StrictCurve.Global V W) :
    Both (fastIdeal V W) (slowIdeal V W) (family W) := by
  have d := ProjectiveMarks.lifted a.changes
  have b := SeamAffine.all_charts a.changes
  apply local_pair
  intro x
  rcases RadialChart.covering d (chooseAll d) x with h|⟨j,i,h⟩
  · exact ⟨_,plain W,plain_open W,h,plain_relative a b⟩
  exact ⟨_,entry d (chooseAll d j) i,entry_open ..,h,along_marks a b d _ _⟩

end
end EPI.Incidence.Coble.RelativeCurve
