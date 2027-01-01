import EPI.SeamGlobalBridgeReadout

/-! The intrinsic readout is the original polynomial coordinate on each chart of the normal equations. -/
namespace EPI.Incidence.Coble.GlobalBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.SplitSections EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.LocalDisk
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
variable [CharZero K] [IsAlgClosed K] (s : Side)
def probe {R : Type u} [CommRing R] [Algebra K R] (P : Polynomial R) :
    Polynomial K →+* polynomialRingAt P :=
  (Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (algebraMap K R))

def mapVariable (j : Index V) : Polynomial K →+* EquationRing Q s j :=
  probe (equation j.1.2.val Q j.1.1 j.2 s)

theorem substitution (j : Index V) (l : Fin (number s)) :
    (valueAt Q s j l).comp (mapVariable Q s j) =
    (algebraMap K (GroundRing Q j)).comp (Polynomial.aeval (parameter e s l)).toRingHom := by
  apply RingHom.ext
  intro P
  change valueAt Q s j l (Ideal.Quotient.mk _ (P.map (algebraMap K (GroundRing Q j)))) = _
  rw [on_coordinates,Polynomial.eval_map,eval₂_at_apply,RingHom.comp_apply]
  simp

omit [CharZero K] [IsAlgClosed K] in
theorem restrict_ground {Z : Scheme.{u}} {R : Type u} [CommRing R] [Algebra K R]
    (φ : A →ₐ[K] R) (i : SpecOf A ⟶ Z) (g : Z ⟶ SpecOf K) (h : i ≫ g = structureMap K A) :
    (LineScheme.pull φ ≫ i) ≫ g = structureMap K R := by
  rw [Category.assoc,h,over_field]

omit [CharZero K] [IsAlgClosed K] in
theorem ground_lower (j : Index V) :
    lower r Q j ≫ ground r Q = structureMap K (GroundRing Q j) :=
  restrict_ground (localize j.1.2.val Q j.1.1 j.2) (includePiece r Q j.1)
    (ground r Q) (ground_restrict r Q j.1)

end
end EPI.Incidence.Coble.GlobalBridge
