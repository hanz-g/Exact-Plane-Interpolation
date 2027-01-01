import EPI.SeamGlobalBridgeAssembly

/-! The global sections restrict to evaluation at the precise indicated coordinates in the actual equations. -/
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
def valueAt (j : Index V) (l : Fin (number s)) : EquationRing Q s j →+* GroundRing Q j :=
  Copies.read (solution j.1.2.val Q j.1.1 j.2 s) l

theorem on_coordinates (j : Index V) (l : Fin (number s)) (P : Polynomial (GroundRing Q j)) :
    valueAt Q s j l (Ideal.Quotient.mk _ P) =
      P.eval (algebraMap K (GroundRing Q j) (parameter e s l)) :=
  evaluate j.1.2.val Q j.1.1 j.2 s l P

theorem on_locus (j : Index V) (l : Fin (number s)) :
    Spec.map (CommRingCat.ofHom (valueAt Q s j l)) ≫ piece r Q s j =
      lower r Q j ≫ branch r Q s l :=
  Copies.evaluation_copy (covers r Q s) j l

theorem section_eq (l : Fin (number s)) : branch r Q s l ≫ down r Q s = 𝟙 _ :=
  Copies.copy_route (covers r Q s) l

theorem covers_bridge (x : bridges r Q s) :
    ∃ j : Index V, ∃ y, piece r Q s j y = x :=
  Copies.jointly (covers r Q s) x

theorem unique (x : bridges r Q s) : ∃! l, x ∈ Set.range (branch r Q s l) :=
  Copies.copy_unique (covers r Q s) x

end
end EPI.Incidence.Coble.GlobalBridge
