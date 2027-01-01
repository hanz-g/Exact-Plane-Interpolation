import EPI.SeamProperCurves

/-! Simultaneous proper smooth normal curves and a finite étale presentation on the same marked lift. -/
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
def Complete (V : LocalDisk.Cover Y f) [CharZero K] [IsAlgClosed K] : Prop :=
  Realized V ∧ ∃ r : Resolution V, ∀ Q : NormalBase.Quartics (point e),
    IsProper (ground r Q) ∧ SmoothOfRelativeDimension 1 (ground r Q) ∧
    (∃ E : center r Q ≅ ProjCoordinates.space K 1,
      E.hom ≫ ProjCoordinates.ground K 1 = ground r Q) ∧
    ∀ s : Side, IsFinite (down r Q s) ∧ Etale (down r Q s) ∧
      IsProper (down r Q s ≫ ground r Q) ∧ SmoothOfRelativeDimension 1 (down r Q s ≫ ground r Q) ∧
      Nat.card ↥(irreducibleComponents (bridges r Q s)) = number s

theorem complete [CharZero K] [IsAlgClosed K] (r : Resolution V) : Complete V :=
  ⟨realized r,r,fun Q => ⟨proper_center r Q,smooth_center r Q,⟨centerProj r Q,center_base r Q⟩,
    fun s => ⟨finite_down r Q s,etale_down r Q s,proper_normal r Q s,
      smooth_normal r Q s,GlobalBridge.count r Q s⟩⟩⟩

open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk

theorem geometric_complete [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Complete V := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,a⟩ := geometric_resolution e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,complete a⟩

theorem complex_complete :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Complete V := geometric_complete _

end
end EPI.Incidence.Coble.ProperBridge
