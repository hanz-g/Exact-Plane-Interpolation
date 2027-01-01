import EPI.SeamProperFinite

/-! The center and both glued normal zero schemes are proper, and their projections are finite étale. -/
namespace EPI.Incidence.Coble.ProperBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
open EPI.Incidence.Coble.Copies
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable (r : Resolution V) (Q : NormalBase.Quartics (point e))
open EPI.Incidence.Coble.GlobalBridge
variable [CharZero K] [IsAlgClosed K] (s : Side)
theorem finite_down : IsFinite (down r Q s) :=
  finite_route (GlobalBridge.covers r Q s)

theorem etale_down : Etale (down r Q s) :=
  etale_route (GlobalBridge.covers r Q s)

omit [CharZero K] [IsAlgClosed K] in
theorem proper_center : IsProper (ground r Q) := by
  unfold ground
  infer_instance

theorem proper_normal : IsProper (down r Q s ≫ ground r Q) := by
  have := finite_down r Q s
  have := proper_center r Q
  infer_instance

theorem flat_down : Flat (down r Q s) := by
  have := etale_down r Q s
  infer_instance

def centerProj : center r Q ≅ ProjCoordinates.space K 1 :=
  normalization r Q ≪≫ asIso (ProjCoordinates.canonical K)

omit [CharZero K] [IsAlgClosed K] in
theorem center_base :
    (centerProj r Q).hom ≫ ProjCoordinates.ground K 1 = ground r Q := by
  rw [centerProj,Iso.trans_hom,asIso_hom,Category.assoc,ProjCoordinates.canonical_ground]
  rfl

end
end EPI.Incidence.Coble.ProperBridge
