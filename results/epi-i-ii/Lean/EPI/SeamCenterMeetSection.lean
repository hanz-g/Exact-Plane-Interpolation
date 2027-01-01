import EPI.SeamCenterMeetUnique

/-! The actual unique generic intersection is the lift over the original power series ring of this same central crossing. -/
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

theorem integral_zero {x : Fin 2 → PowerSeries K}
    (p : eval (genericMap K ∘ x) (genericOf S) = 0) : eval x (whole S) = 0 := by
  apply generic_inj K
  rw [MvPolynomial.map_eval,map_zero]
  exact p

set_option maxRecDepth 6500 in
theorem generic_section (H : LocalModel e v₀ q s P₀ Y) (μ : Geometric K)
    (V : Cover Y (μ • s)) :
    ∃ x : Fin 2 → PowerSeries K, PowerSeries.constantCoeff ∘ x = 0 ∧
      P₀ = source (v₀ 0) 1 (genericMap K ∘ x) ∧
      eval x (whole (Y.first 1)) = 0 ∧ eval x (whole (V.slow.first 1)) = 0 := by
  obtain ⟨Z,a,n,h⟩ := H.section_at_first
  choose x p r using a
  have d : genericMap K ∘ x = Z := funext r
  have k : q ∈ markedIdeal (v₀ 0) ^ 23 := (mem_sections.mp H.fast_mem).2 0
  have b : μ • s ∈ sections v₀ slow := Submodule.smul_mem _ μ H.slow_actual.mem
  have t : μ • s ∈ markedIdeal (v₀ 0) ^ 1 := (mem_sections.mp b).2 0
  have f := H.single.cross.2.1
  have g : eval P₀ (μ • s) = 0 := by rw [MvPolynomial.smul_eq_C_mul,map_mul,H.single.cross.2.2.1,mul_zero]
  rw [h,strict_value 1 Z k] at f
  rw [h,strict_value 1 Z t] at g
  refine ⟨x,funext p,by rw [d,h],integral_zero ?_,integral_zero ?_⟩
  · rw [d,show genericOf (Y.first 1) = _ from (Y.at_first 1).equation]
    exact (mul_eq_zero.mp f).resolve_left (pow_ne_zero _ n)
  rw [d,show genericOf (V.slow.first 1) = _ from (V.slow.first_eq 1).member]
  exact (mul_eq_zero.mp g).resolve_left (pow_ne_zero _ n)

end
end EPI.Incidence.Coble.CenterMeet
