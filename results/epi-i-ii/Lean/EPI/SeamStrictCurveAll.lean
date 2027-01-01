import EPI.SeamStrictCurvePair

/-! Both proper curves on the marked blowup, agreeing with all twenty pairs of computed exceptional charts and the unchanged outside. -/
namespace EPI.Incidence.Coble.StrictCurve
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
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.PlaneOverlap
open EPIOneMarkedRees EPI.PolynomialJet Image

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
variable [CharZero K] (h : MovingForm.Equations V) (t : Orders v₀ q s)
variable (m : MarkChanges V W) (d : Separated W)

include h t m in
theorem first (L : ProjectiveMarks.Window W 0) (i : Fin 2) :
    Pair V d L i (Y.first i) (V.slow.first i) :=
  pair h d L i (m.first i).exists.choose_spec t.first_fast t.first_slow
    (Y.at_first i).equation (V.slow.first_eq i).member

include h t m in
theorem old (r : Fin 9) (L : ProjectiveMarks.Window W (indexOf r)) (i : Fin 2) :
    Pair V d L i (Y.old r i) (V.slow.old r i) :=
  pair h d L i (m.old r i).exists.choose_spec (t.old_fast r) (t.old_slow r)
    (Y.at_old r i).equation (V.slow.old_eq r i).member

structure Global (V : Cover Y s) (W : Ten → Fin 2 → PowerSeries K) : Prop where
  equations : MovingForm.Equations V
  orders : Orders v₀ q s
  changes : MarkChanges V W
  fast_proper : IsProper ((transform W (MovingForm.fast V)).subschemeι ≫ family W)
  slow_proper : IsProper ((transform W (MovingForm.slow V)).subschemeι ≫ family W)
  fast_outside : (transform W (MovingForm.fast V)).comap (plain W) =
    (MovingForm.fast V).comap (outside W).ι
  slow_outside : (transform W (MovingForm.slow V)).comap (plain W) =
    (MovingForm.slow V).comap (outside W).ι
  first : ∀ (d : Separated W) (L : ProjectiveMarks.Window W 0) (i : Fin 2),
    Pair V d L i (Y.first i) (V.slow.first i)
  old : ∀ (d : Separated W) (r : Fin 9) (L : ProjectiveMarks.Window W (indexOf r)) (i : Fin 2),
    Pair V d L i (Y.old r i) (V.slow.old r i)

include h t m in
theorem global : Global V W :=
  ⟨h,t,m,proper _ _,proper _ _,on_plain _ _,on_plain _ _,first h t m,old h t m⟩

end
end EPI.Incidence.Coble.StrictCurve
