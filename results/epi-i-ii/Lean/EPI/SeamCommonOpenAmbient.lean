import EPI.SeamCommonOpenTransfer

/-! Each localization of the plane coordinate ring avoiding the marks gives the same open inside the strict transform. -/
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
variable {T : Scheme.{u}}

theorem in_surface (W : Ten → Fin 2 → K) (I : (ProjectiveMarks.Plane K).IdealSheafData)
    (f : Bin K) (l : I.comap (ProjectiveMarks.front K) = Hypersurface.principal f)
    (s : T ⟶ SpecOf (CoordinateRing f)) [IsOpenImmersion s]
    (o : Set.range (s ≫ JacobianOpen.cut f ≫ ProjectiveMarks.front K) ⊆ Set.range (outside W).ι) :
    ∃ t : T ⟶ (StrictCurve.transform W I).subscheme, IsOpenImmersion t ∧
      t ≫ (StrictCurve.transform W I).subschemeι ≫ down W =
        s ≫ JacobianOpen.cut f ≫ ProjectiveMarks.front K := by
  have a : I.subschemeι.ker.comap (ProjectiveMarks.front K) = (JacobianOpen.cut f).ker := by
    rw [ker_subschemeι,l,cut_ideal]
  let i := overlay _ _ _ a
  have b : (s ≫ i) ≫ I.subschemeι = s ≫ JacobianOpen.cut f ≫ ProjectiveMarks.front K := by
    rw [Category.assoc,show i ≫ I.subschemeι = _ from overlay_fac _ _ _ a]
  rw [← b] at o
  obtain ⟨t,u,op,r,k⟩ := transfer I (StrictCurve.transform W I) (outside W).ι (plain W)
    (StrictCurve.on_plain W I).symm (s ≫ i) o
  refine ⟨t,op,?_⟩
  rw [← Category.assoc,← k,Category.assoc,plain_down,r,b]

abbrev Sheet (G : ParameterOpen.Piece K) := SpecOf (ParameterOpen.Surface G)

def toAffine (G : ParameterOpen.Piece K) : Sheet G ⟶ SpecOf (CoordinateRing G.eqn) :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (ParameterOpen.Surface G)))

instance open_affine (G : ParameterOpen.Piece K) : IsOpenImmersion (toAffine G) := by
  unfold toAffine Sheet ParameterOpen.Surface CoordinateRing
  infer_instance

theorem reads (G : ParameterOpen.Piece K) :
    toAffine G ≫ JacobianOpen.cut G.eqn = LineScheme.pull (ParameterOpen.project G) := by
  rw [toAffine,JacobianOpen.cut,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

end
end EPI.Incidence.Coble.CommonOpen
