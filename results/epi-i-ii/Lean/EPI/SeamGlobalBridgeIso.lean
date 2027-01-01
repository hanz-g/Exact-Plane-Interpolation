import EPI.SeamGlobalBridgeComponents
import EPI.SeamCopiesTransport

/-! The explicit disjoint union of projective lines over the ground field, respecting the projection. -/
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
def lines : bridges r Q s ≅ Copies.total (number s) (LineScheme.line K) :=
  Copies.globalIso (covers r Q s) (normalization r Q)

theorem to_line (l : Fin (number s)) :
    branch r Q s l ≫ (lines r Q s).hom =
      (normalization r Q).hom ≫ Copies.sectionOf (LineScheme.line K) l :=
  Copies.global_copy (covers r Q s) (normalization r Q) l

theorem identifies (l : Fin (number s)) :
    rational r Q s l ≫ (lines r Q s).hom = Copies.sectionOf (LineScheme.line K) l := by
  rw [rational,Category.assoc,to_line,Iso.inv_hom_id_assoc]

theorem collapse :
    (lines r Q s).hom ≫ Copies.forget (number s) (LineScheme.line K) =
      down r Q s ≫ (normalization r Q).hom :=
  Copies.global_over (covers r Q s) (normalization r Q)

theorem over_K :
    (lines r Q s).hom ≫ Copies.forget (number s) (LineScheme.line K) ≫ LineScheme.base K =
      down r Q s ≫ ground r Q := by
  rw [← Category.assoc,collapse,ground,Category.assoc]

def linesOver :
    Over.mk (down r Q s ≫ ground r Q) ≅
      Over.mk (Copies.forget (number s) (LineScheme.line K) ≫ LineScheme.base K) :=
  Over.isoMk (lines r Q s) (over_K r Q s)

end
end EPI.Incidence.Coble.GlobalBridge
