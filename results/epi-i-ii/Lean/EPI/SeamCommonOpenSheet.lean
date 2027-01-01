import EPI.SeamCommonOpenMarks

/-! A parameter piece is an actual open of the strict sextic with its given coordinate map over the base field. -/
namespace EPI.Incidence.Coble.CommonOpen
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
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
open EPI.Incidence.Coble.ExceptionalLine
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ} {e : FieldOfDefinition →+* K} {F : H 3 K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {P : Fin 2 → Geometric K}
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.SmoothFiber

abbrev Center (V : Cover Y s) := (FiberEquation.center V).subscheme

def Realizes (V : Cover Y s) (G : ParameterOpen.Piece K) (t : Sheet G ⟶ Center V) :=
  t ≫ (FiberEquation.center V).subschemeι ≫ down (specialList e) =
    LineScheme.pull (ParameterOpen.project G) ≫ ProjectiveMarks.front K

theorem on_sheet (d : Separated (specialList e))
    {U : ParameterOpen.Window e V.equation} (r : U.index = .plain .front)
    (Q : Quartics (Marked.point e)) (i : Fin 2) :
    ∃ t : Sheet (U.piece Q i) ⟶ Center V, IsOpenImmersion t ∧ Realizes V (U.piece Q i) t := by
  have b : SplitSections.Avoids (NormalBase.avoid e (.plain .front)) (U.piece Q i).t := by
    change SplitSections.Avoids _ U.mask
    rw [← r]
    exact U.admissible
  obtain ⟨t,o,h⟩ := in_surface (specialList e) (FiberEquation.sextic V) _
    (center_plane (V:=V) r Q i) (toAffine _) (avoids_front d b)
  rw [← Category.assoc (toAffine _),reads] at h
  exact ⟨t,o,h⟩

theorem over_base {G : ParameterOpen.Piece K} {t : Sheet G ⟶ Center V} (r : Realizes V G t) :
    t ≫ centerMap V = LineScheme.structureMap K (ParameterOpen.Surface G) := by
  rw [centerMap,BlowCenter.family,← Category.assoc,← Category.assoc,Category.assoc t,r,Category.assoc,
    ProjectiveMarks.front,ProjectiveMarks.base,inclusion_base]
  exact LineScheme.over_field (ParameterOpen.project G)

end
end EPI.Incidence.Coble.CommonOpen
