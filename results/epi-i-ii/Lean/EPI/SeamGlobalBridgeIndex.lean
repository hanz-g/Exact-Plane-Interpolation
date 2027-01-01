import EPI.SeamGlobalBridgeStage

/-! A single refined cover of the glued center for both sides. -/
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
abbrev Index (V : LocalDisk.Cover Y f) := LineScheme.Label V × Bool

abbrev GroundRing (Q : NormalBase.Quartics (point e)) (j : Index V) :=
  Stage j.1.2.val Q j.1.1 j.2

def lower (j : Index V) : SpecOf (GroundRing Q j) ⟶ LineScheme.center r Q :=
  pull (localize j.1.2.val Q j.1.1 j.2) ≫ includePiece r Q j.1

instance lower_open (j : Index V) : IsOpenImmersion (lower r Q j) := by
  exact @IsOpenImmersion.comp _ _ _ (pull (localize j.1.2.val Q j.1.1 j.2))
    (includePiece r Q j.1) (toSurface j.1.2.val Q j.1.1 j.2) (LineScheme.open_include r Q j.1)

theorem lower_cover [CharZero K] [IsAlgClosed K] (x : LineScheme.center r Q) :
    ∃ j : Index V, ∃ y, lower r Q j y = x := by
  obtain ⟨l,z,rfl⟩ := reached r Q x
  obtain ⟨b,y,m⟩ := through l.2.val Q l.1 z
  exact ⟨(l,b),y,congrArg (fun t => includePiece r Q l t) m⟩

end
end EPI.Incidence.Coble.GlobalBridge
