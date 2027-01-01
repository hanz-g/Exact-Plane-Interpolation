import EPI.SeamLabelNormalize

/-! Retain the zero entry of the triangular comparison matrix off the first exceptional divisor. -/
namespace EPI.Incidence.Coble.LabelFrame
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
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.Moments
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

variable {M N : Frame K} {ν : Fin 2 → K}

variable {W : Levels → Bin K} {k₀ k₁ t₀ : K}
variable {d₀ : ℕ} {H₀ : Levels → H d₀ K} {P : Fin d₀ → K}

theorem triangular [CharZero K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (l : FastSmooth.Comparison H₀ P R₀ ν k₀ k₁ t₀)
    (a : eval ν (Cusp.axis K) ≠ 0) (b : k₁ ≠ 0) (c : t₀ ≠ 0) :
    ∃ M, Ruling (point e) ν (fiberAt P H₀) M ∧ M.r = 0 := by
  have f (v w : K) := l.value v w
  simp only [split_change e s,pair_change] at f
  have nz : k₀ ≠ 0 := by
    intro h
    have r := f 0 1
    rw [h,zero_mul,mul_zero,mul_zero,mul_one,add_zero] at r
    exact mul_ne_zero b (split_right e (mul_ne_zero a c)) r.symm
  refine ⟨⟨eval ν (Cusp.axis K),0,eval ν (conic K),eval ν (Cusp.axis K)*t₀,
    by rw [zero_mul,sub_zero];exact mul_ne_zero a (mul_ne_zero a c)⟩,⟨rfl,rfl,
    k₀,k₁,nz,b,fun v w => ?_⟩,rfl⟩
  simp only [FastContacts.Frame.left,FastContacts.Frame.right,zero_mul,add_zero,f,mul_assoc,add_comm (eval ν (conic K)*v)]

end
end EPI.Incidence.Coble.LabelFrame
