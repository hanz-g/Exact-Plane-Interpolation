import EPI.SeamCenterMeetLocal

/-! Every local base change with residue K has exactly the image of the integral crossing in this formal neighborhood. -/
namespace EPI.Incidence.Coble.CenterMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

open FastCurve
variable {y₀ : Input → PowerSeries K} {P₀ : Fin 2 → Geometric K}
variable {F₀ : H 3 K} {O : Ten → Geometric K × Geometric K}
variable {X₀ : Fin 2 → Geometric K} {u₀ : Fin 2 → K}
variable {q₀ : Bin (Geometric K)} {c : Geometric K}

variable {J₀ : Ten} {r₀ : Fin 9}

variable {π : A →+* K} {α : K →+* A} {φ : PowerSeries K →+* A}
variable [CharZero K] [IsAlgClosed K]
variable {r₁ r₂ : (Fin 2 → PowerSeries K) × PowerSeries K}

structure Through (V : Cover Y s) (P : Fin 2 → Geometric K)
    (r : (Fin 2 → PowerSeries K) × PowerSeries K) : Prop where
  original : P = source (v₀ 0) 1 (genericMap K ∘ r.1)
  fast : IntegralPoint (Y.first 1) r
  slow : IntegralPoint (V.slow.first 1) r

theorem Through.universal (c : Through V P₀ r₁)
    (l : ∀ x, π x ≠ 0 → IsUnit x) (h : π.comp φ = PowerSeries.constantCoeff)
    (r : (Fin 2 → A) × A) :
    On (Y.first 1) π φ r ∧ On (V.slow.first 1) π φ r ↔ r = (φ ∘ r₁.1,φ r₁.2) := by
  have a := c.fast.change h
  have b := c.slow.change h
  exact ⟨fun w => local_unique V l h w.1 w.2 a b,fun w => w.symm ▸ And.intro a b⟩

theorem Through.unique (c : Through V P₀ r₁)
    (p : IntegralPoint (Y.first 1) r₂) (q : IntegralPoint (V.slow.first 1) r₂) :
    r₂ = r₁ := by
  have l (x : PowerSeries K) (h : PowerSeries.constantCoeff x ≠ 0) : IsUnit x :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  have d : PowerSeries.constantCoeff.comp (RingHom.id (PowerSeries K)) =
      PowerSeries.constantCoeff := RingHom.comp_id _
  exact (c.universal l d _).mp ⟨p.change d,q.change d⟩

theorem through (H : LocalModel e v₀ q s P₀ Y) (μ : Geometric K) (V : Cover Y (μ • s)) :
    ∃! r, Through V P₀ r := by
  obtain ⟨r,p,f,g⟩ := integral_joint H μ V
  have c : Through V P₀ r := ⟨p,f,g⟩
  exact ⟨r,c,fun _ b => c.unique b.fast b.slow⟩
end
end EPI.Incidence.Coble.CenterMeet
