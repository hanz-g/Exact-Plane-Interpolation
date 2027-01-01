import EPI.SeamGlobalBridgeRead
import EPI.SeamGlobalBridgeIndex

/-! The glued normal zero schemes and their cartesian restrictions over every refined center piece. -/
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

abbrev EquationRing (Q : NormalBase.Quartics (point e)) (s : Side) (j : Index V) :=
  RingOf j.1.2.val Q j.1.1 j.2 s

def above (j : Index V) : Copies.Patch (number s) (LineScheme.center r Q) where
  A := GroundRing Q j
  B := EquationRing Q s j
  splitAlg := solution j.1.2.val Q j.1.1 j.2 s
  toBase := lower r Q j
  op := lower_open r Q j

theorem covers : Copies.Covers (above r Q s) := lower_cover r Q

abbrev bridges := Copies.glued (covers r Q s)

def labeled : bridges r Q s ≅ Copies.total (number s) (LineScheme.center r Q) :=
  Copies.iso (covers r Q s)

def piece (j : Index V) : SpecOf (EquationRing Q s j) ⟶ bridges r Q s :=
  Copies.inclusion (covers r Q s) j

instance open_piece (j : Index V) : IsOpenImmersion (piece r Q s j) :=
  Copies.inclusion_open (covers r Q s) j

def down : bridges r Q s ⟶ LineScheme.center r Q := Copies.route (covers r Q s)

def branch (l : Fin (number s)) : LineScheme.center r Q ⟶ bridges r Q s :=
  Copies.copy (covers r Q s) l

theorem square (j : Index V) :
    IsPullback (Copies.projection (GroundRing Q j) (EquationRing Q s j))
      (piece r Q s j) (lower r Q j) (down r Q s) :=
  Copies.fiber_square (covers r Q s) j

end
end EPI.Incidence.Coble.GlobalBridge
