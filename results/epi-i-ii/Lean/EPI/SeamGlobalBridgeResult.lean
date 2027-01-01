import EPI.SeamGlobalBridgeIntersection

/-! The one smoothing and the two rational normal schemes with their full local equations. -/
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
def Realized (V : LocalDisk.Cover Y f) [CharZero K] [IsAlgClosed K] : Prop :=
  ∃ r : Resolution V, ∀ Q : NormalBase.Quartics (point e),
    IsIntegral (LineScheme.center r Q) ∧
    Nat.card ↥(irreducibleComponents (bridges r Q .fast)) = 11 ∧
    Nat.card ↥(irreducibleComponents (bridges r Q .slow)) = 1 ∧
    ∀ s, ∃ E : bridges r Q s ≅ Copies.total (number s) (LineScheme.line K),
      E.hom ≫ Copies.forget (number s) (LineScheme.line K) = down r Q s ≫ (normalization r Q).hom ∧
      (∀ l, rational r Q s l ≫ E.hom = Copies.sectionOf (LineScheme.line K) l) ∧
      ∀ j, IsPullback (Copies.projection (GroundRing Q j) (EquationRing Q s j))
        (piece r Q s j) (lower r Q j) (down r Q s)

theorem realized [CharZero K] [IsAlgClosed K] (r : Resolution V) : Realized V :=
  ⟨r,fun Q => ⟨center_integral r Q,(counts r Q).1,(counts r Q).2,fun s =>
    ⟨lines r Q s,collapse r Q s,identifies r Q s,square r Q s⟩⟩⟩

open EPI.Incidence.Coble.CenterMeet

theorem geometric_bridges [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Realized V := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,a⟩ := geometric_resolution e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,realized a⟩

theorem complex_bridges :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Realized V := geometric_bridges _

end
end EPI.Incidence.Coble.GlobalBridge
