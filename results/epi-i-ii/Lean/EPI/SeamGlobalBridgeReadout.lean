import EPI.SeamGlobalBridgeIso
import EPI.SeamCopiesExtension

/-! One global coordinate and the base projection determine morphisms to the glued normal schemes. -/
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
omit [IsAlgClosed K] in
theorem parameter_distinct : Function.Injective (parameter e s) := by
  cases s with
  | slow =>
    change Function.Injective (fun _ : Fin 1 => (0:K))
    exact fun _ _ _ => Subsingleton.elim _ _
  | fast =>
    intro i j h
    by_contra d
    have z : IsUnit (parameter e .fast i - parameter e .fast j) :=
      BridgeProduct.marked_distinct e (RingHom.id K) i j d
    rw [h,sub_self] at z
    exact not_isUnit_zero z

def readout : bridges r Q s ⟶ SpecOf (Polynomial K) :=
  (labeled r Q s).hom ≫ Copies.weight (ground r Q) (parameter e s)

theorem branch_readout (l : Fin (number s)) :
    branch r Q s l ≫ readout r Q s = ground r Q ≫ Copies.value (parameter e s l) := by
  rw [readout,← Category.assoc]
  change (Copies.copy (covers r Q s) l ≫ (Copies.iso (covers r Q s)).hom) ≫ _ = _
  rw [Copies.copy_iso,Copies.weight_copy]

theorem joint {Z : Scheme.{u}} (a b : Z ⟶ bridges r Q s) :
    a = b ↔ a ≫ down r Q s = b ≫ down r Q s ∧ a ≫ readout r Q s = b ≫ readout r Q s := by
  refine ⟨fun h => by rw [h];exact ⟨rfl,rfl⟩,fun ⟨g,t⟩ => ?_⟩
  rw [← cancel_mono (labeled r Q s).hom]
  apply Copies.separates (ground r Q) (parameter e s) (parameter_distinct s)
  · rw [Category.assoc,Category.assoc]
    exact g
  · rw [Category.assoc,Category.assoc]
    exact t

end
end EPI.Incidence.Coble.GlobalBridge
