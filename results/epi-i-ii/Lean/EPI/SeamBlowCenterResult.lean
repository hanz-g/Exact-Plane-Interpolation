import EPI.SeamBlowCenterCover

/-! The proper blowup on the given formal solution, with an effective Cartier exceptional divisor and the specified full window preimages. -/
namespace EPI.Incidence.Coble.BlowCenter
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {X Y Z : Scheme.{u}} {j k : Ten}
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.Cusp Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.Normal
variable {K : Type u} [Field K] {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : H 2 (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y s}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
def Presented (W : Ten → Fin 2 → R) : Prop :=
  IsProper (down W) ∧ IsProper (family W) ∧ IsLocallyNoetherian (Surface W) ∧
    (exceptional W).IsEffectiveCartier ∧ IsIso (down W ∣_ outside W) ∧
    ∃ d : Separated W, ∃ L : Neighborhoods W,
      (∀ j, IsPullback (contract (radialIdeal (L j))) (upstairs d (L j)) (around (L j)) (down W)) ∧
      (∀ x : Surface W, x ∈ Set.range (plain W) ∨ ∃ j, x ∈ Set.range (upstairs d (L j))) ∧
      Pairwise (fun j k => Set.range (upstairs d (L j)) ∩ Set.range (upstairs d (L k)) ⊆
        Set.range (plain W))

theorem present [IsNoetherianRing R] (d : Separated W) : Presented W :=
  ⟨proper_down W,proper_surface W,noetherian W,exceptional_cartier W,iso_outside W,d,chooseAll d,
    fun j => upstairs_square d (chooseAll d j),cover_surface d _,fun j k h =>
      overlaps d (chooseAll d j) (chooseAll d k) h⟩

open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk

theorem geometric_surface [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        MarkedPlane W ∧ Presented W := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,b⟩ := geometric_plane e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,b,present b.1⟩

theorem complex_surface :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        MarkedPlane W ∧ Presented W := geometric_surface _

end
end EPI.Incidence.Coble.BlowCenter
