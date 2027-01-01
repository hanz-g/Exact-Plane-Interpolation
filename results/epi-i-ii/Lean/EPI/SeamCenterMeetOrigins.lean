import EPI.SeamCenterMeetLinear

/-! Remember on the very same cover the second-order origin of the slow correction and the actual generic input of the fast equation. -/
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

structure Origins (V : Cover Y s) (y : Input → PowerSeries K) : Prop where
  marks_eq : v₀ = marks (genericMap K) y
  fast_eq : q = fastForm (genericMap K) y
  solution : Solution (base (point e) (affine V.equation) V.velocity V.planeRows V.correction) y
  offset : ∃ r' : Bin (Geometric K), Linked (standard K) (0 : Bin K) r' ∧
    s = (generic (genericMap K) y).sextic + r' * C (step K)

theorem small_offset (p : ValuedArc.Pencil (standard K) e F₀ O v₀ j' q₀ c)
    (t : At (standard K) u₀ X₀) (m : v₀ 0 = move (step K) X₀) (o : O 0 = (0,0))
    (l : Related (standard K) 0 (step K)) :
    ∃ r' : Bin (Geometric K), Linked (standard K) (0 : Bin K) r' ∧
      j' + c • (q₀*q₀) = j' + r' * C (step K) := by
  have n : step K ≠ 0 := step_ne (generic_inj K)
  have d := SlowContacts.second_order p t m o l n
  obtain ⟨q,h,_⟩ := p.perturbation
  have b := (of_coeff (Coeff.constant d)).mul h
  rw [map_zero,zero_mul] at b
  refine ⟨_,b,?_⟩
  rw [MvPolynomial.smul_eq_C_mul,mul_right_comm,← map_mul,div_mul_cancel₀ _ n]

end
end EPI.Incidence.Coble.CenterMeet
