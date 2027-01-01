import EPIPaperINodeCount

/-! For every special point use the actual parameter and both local charts. The two non-smooth branches have equation uv = t on every nilpotent test ring. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

universe u

def HasNode (S : Expansion K m) (z : Fin 2 → K) : Prop :=
  ∀ (A : Type u) [CommRing A] (ρ : A →+* K) (ι : K →+* A), Thick ρ ι →
    ∃ E : Total ρ ι z S.base S.layer ≃ Parameters ρ, ∀ p,
      (E p).val = totalCoordinates p ∧
      p.val.1 PowerSeries.X = (E p).val.1 * (E p).val.2

def SmoothOld (S : Expansion K m) (z : Fin 2 → K) : Prop :=
  ∀ (A : Type u) [CommRing A], ∃ i : Fin 2,
    ∀ (ρ : A →+* K) (ι : K →+* A) (φ : PowerSeries K →+* A),
      Thick ρ ι → ρ.comp φ = PowerSeries.constantCoeff →
      Function.Bijective (fun x : OldDisk φ ρ S z => oldProjection i x)

def SmoothBridge (S : Expansion K m) (z : Fin 2 → K) : Prop :=
  eval z (residualBase S) = 0 → ∀ (A : Type u) [CommRing A], ∃ i : Fin 2,
    ∀ t : K, atPair t 1 (fiberAt z (residualRows S)) = 0 →
    ∀ (ρ : A →+* K) (ι : K →+* A) (φ : PowerSeries K →+* A),
      Thick ρ ι → ρ.comp φ = PowerSeries.constantCoeff →
      Function.Bijective (fun x : FiniteDisk φ ρ S z t => baseProjection i x)

def LocalType (S : Expansion K m) (z : Fin 2 → K) : Prop :=
  SmoothBridge.{u,_} S z ∧
    (Blocked S z → HasNode.{u,_} S z) ∧
    (eval z (residualRows S 0) = 0 → ¬ Blocked S z → SmoothOld.{u,_} S z)

theorem local_type (b : regular S z) : LocalType.{u,_} S z := by
  refine ⟨?_,?_,?_⟩
  · intro h A _
    obtain ⟨i,g⟩ := b.at_finite (A:=A) h
    exact ⟨i,fun t r _ _ _ => g t r⟩
  · intro h A _ ρ ι l
    exact total_disk l ((blocked_iff b).mp h)
  intro p e A _
  have n : eval z (residualBase S) ≠ 0 := fun t => e (node_blocked (b.contact t p))
  obtain ⟨i,g⟩ := b.outside (A:=A) n p
  exact ⟨i,fun _ _ _ => g⟩

theorem simultaneous_type [CharZero K] [IsAlgClosed K] (b : Window K) (w : Allowed e b) :
    LocalType.{u,_} (fast V b) b.xy ∧ LocalType.{u,_} (slow V b) b.xy :=
  ⟨local_type (regular_both V b w).2.1,local_type (regular_both V b w).2.2⟩

end
end EPI.Incidence.Coble.SpecialNode
