import EPI.SeamGlobalBridgeSections

/-! All irreducible components, with their actual rational parametrizations. -/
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
theorem clopen (l : Fin (number s)) : IsClopen (Set.range (branch r Q s l)) :=
  Copies.clopen (covers r Q s) l

theorem irreducible (T : Set (bridges r Q s)) :
    T ∈ irreducibleComponents (bridges r Q s) ↔ ∃ l, Set.range (branch r Q s l) = T := by
  have := center_integral r Q
  exact Copies.components_iff (covers r Q s) T

theorem count : Nat.card ↥(irreducibleComponents (bridges r Q s)) = number s := by
  have := center_integral r Q
  exact Copies.count (covers r Q s)

theorem counts :
    Nat.card ↥(irreducibleComponents (bridges r Q .fast)) = 11 ∧
    Nat.card ↥(irreducibleComponents (bridges r Q .slow)) = 1 :=
  ⟨count r Q .fast,count r Q .slow⟩

def rational (l : Fin (number s)) : LineScheme.line K ⟶ bridges r Q s :=
  (normalization r Q).inv ≫ branch r Q s l

instance open_rational (l : Fin (number s)) : IsOpenImmersion (rational r Q s l) :=
  @IsOpenImmersion.comp _ _ _ _ _ (by infer_instance) (Copies.copy_open (covers r Q s) l)

theorem retraction (l : Fin (number s)) :
    rational r Q s l ≫ down r Q s ≫ (normalization r Q).hom = 𝟙 _ := by
  rw [rational,Category.assoc,← Category.assoc (branch r Q s l),section_eq,
    Category.id_comp,Iso.inv_hom_id]

end
end EPI.Incidence.Coble.GlobalBridge
