import EPI.SeamLineSchemeOver

/-! The common smoothing carries the two-chart projective line as its glued strict-transform center. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
def Presented (V : LocalDisk.Cover Y f) : Prop :=
  ∃ b : Resolution V, ∀ Q : NormalBase.Quartics (point e),
    IsIntegral (center b Q) ∧
    (∃ s : Finset (Label V), ∀ x : center b Q, ∃ j ∈ s, ∃ y, includePiece b Q j y = x) ∧
    ∃ p : center b Q ≅ LineScheme.line K, p.hom ≫ base K = ground b Q ∧
      ∀ j, includePiece b Q j ≫ p.hom = localMap Q j

theorem presented (b : Resolution V) : Presented V :=
  ⟨b,fun Q => ⟨center_integral b Q,finite_pieces b Q,normalization b Q,rfl,on_piece b Q⟩⟩

open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.CenterMeet

theorem geometric_center [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Presented V := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,a⟩ := geometric_resolution e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,presented a⟩

theorem complex_center :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Presented V := geometric_center _

end
end EPI.Incidence.Coble.LineScheme
