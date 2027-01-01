import EPI.SeamCenterMeetUniversal

/-! Classification on representatives for every unmarked point and every exceptional direction of this same atlas. -/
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
open EPI.Leading
variable {W₀ : Ten → Fin 2 → PowerSeries K}
variable {G₀ : Levels → Bin K}
variable [CharZero K] [IsAlgClosed K]

structure Classified (V : Cover Y s) (P : Fin 2 → Geometric K)
    (y : Input → PowerSeries K) (W : Ten → Fin 2 → PowerSeries K) : Prop
    extends Compatible V W, Origins V y where
  degree : s.totalDegree ≤ 6
  away : ∀ (i : Patch) (z : Fin 2 → K), ¬ OnMark (point e) (vector z i) →
    ∀ a b, ¬ Common (swift V i) (gentle V i) z a b
  older : ∀ (r : Fin 9) (i : Fin 2) (z : Fin 2 → K), z 0 = 0 →
    ∀ a b, ¬ Common (Y.old r i) (V.slow.old r i) z a b
  first_mark : ∀ (i : Fin 2) (z : Fin 2 → K), z 0 = 0 → ∀ a b,
    Common (Y.first i) (V.slow.first i) z a b ↔ i = 1 ∧ z = 0 ∧ a ≠ 0 ∧ b = 0
  transverse : NodeLocal.Contact 0 (MvPolynomial.map PowerSeries.constantCoeff (whole (Y.first 1)))
    (MvPolynomial.map PowerSeries.constantCoeff (whole (V.slow.first 1)))
  lift : ∃! r, Through V P r

set_option maxRecDepth 6500 in
theorem classify (H : LocalModel e v₀ q s P₀ Y) (μ : Geometric K)
    {V : Cover Y (μ • s)} (l : Origins V y₀) : ∃ W, Classified V P₀ y₀ W := by
  have b : μ • s ∈ sections v₀ slow := Submodule.smul_mem _ μ H.slow_actual.mem
  choose W d using fun i => (arc_point (mark_coord H.rigid.1.marks i)).exists
  have a : MarkChanges V W := ⟨d,first_change V H.fast_mem b (d 0),
    fun r => old_change V H.fast_mem b (d (indexOf r))⟩
  have k : (μ • s).totalDegree ≤ 6 := (mem_sections.mp b).1
  have f := fronts V (mem_sections.mp H.fast_mem).1 k
  exact ⟨W,⟨interchanges a,f⟩,l,k,fun i _ h _ _ => l.off_plane k i h,
    fun r i _ h _ _ => l.off_old r i h,fun _ _ h _ _ => first_iff V h,
    lifted_contact V,through H μ V⟩
end
end EPI.Incidence.Coble.CenterMeet
