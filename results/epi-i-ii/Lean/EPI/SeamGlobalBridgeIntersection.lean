import EPI.SeamGlobalBridgeJudge

/-! The actual overlap represents simultaneous agreement of marked and normalized normal coordinates. -/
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
variable (j : Index V) (φ : EquationRing Q s j →ₐ[K] A)
variable (k' : Index V) (ψ : EquationRing Q s k' →ₐ[K] A)

theorem overlap :
    MixedInverse.Agrees (ambient Q s j φ) (ambient Q s k' ψ) ∧
        φ (testX Q s j) = ψ (testX Q s k') ↔
    ∃! d : SpecOf A ⟶ pullback (piece r Q s j) (piece r Q s k'),
      d ≫ pullback.fst _ _ = LineScheme.pull φ ∧
      d ≫ pullback.snd _ _ = LineScheme.pull ψ := by
  rw [← tested r Q s j φ k' ψ]
  constructor
  · intro h
    refine ⟨pullback.lift _ _ h,⟨pullback.lift_fst ..,pullback.lift_snd ..⟩,?_⟩
    intro d m
    apply pullback.hom_ext
    · rw [m.1,pullback.lift_fst]
    · rw [m.2,pullback.lift_snd]
  · rintro ⟨d,⟨h,l⟩,_⟩
    rw [← h,← l,Category.assoc,Category.assoc,pullback.condition]

theorem rational_range (l : Fin (number s)) :
    Set.range (rational r Q s l) = Set.range (branch r Q s l) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(normalization r Q).inv y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨(normalization r Q).hom y,by rw [← Scheme.Hom.comp_apply,rational,Iso.hom_inv_id_assoc]⟩

theorem full_list (T : Set (bridges r Q s)) :
    T ∈ irreducibleComponents (bridges r Q s) ↔ ∃ l, Set.range (rational r Q s l) = T := by
  rw [irreducible]
  simp only [rational_range]

end
end EPI.Incidence.Coble.GlobalBridge
