import EPI.SeamCenterMeetThick

/-! Construct the common strict section integrally and pull it back without changing the parameter. -/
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
def IntegralPoint (S : Expansion K m) (r : (Fin 2 → PowerSeries K) × PowerSeries K) :=
  SeamPoint PowerSeries.constantCoeff 0 S.base S.layer PowerSeries.X r.1 r.2

theorem IntegralPoint.change {r : (Fin 2 → PowerSeries K) × PowerSeries K}
    (a : IntegralPoint S r) (h : π.comp φ = PowerSeries.constantCoeff) :
    On S π φ (φ ∘ r.1,φ r.2) := NodeLocal.point_map h a

theorem integral_ratio {x : Fin 2 → PowerSeries K} {u : PowerSeries K}
    (p : PowerSeries.constantCoeff ∘ x = 0)
    (f : eval x (whole S) = 0) (d : IsUnit (eval x S.base))
    (t : eval x S.base * u = PowerSeries.X) :
    IntegralPoint S (x,u) := by
  have b := congrArg PowerSeries.constantCoeff t
  rw [map_mul,PowerSeries.constantCoeff_X] at b
  have n := (d.map (PowerSeries.constantCoeff : PowerSeries K →+* K)).ne_zero
  refine ⟨p,(mul_eq_zero.mp b).resolve_left n,t,?_⟩
  change eval x (assembled S.base S.layer) = 0 at f
  rw [assembled,seam_factor _ x t] at f
  exact (d.pow m).mul_left_cancel (f.trans (mul_zero _).symm)

theorem integral_joint [CharZero K] [IsAlgClosed K]
    (H : LocalModel e v₀ q s P₀ Y) (μ : Geometric K) (V : Cover Y (μ • s)) :
    ∃ r, P₀ = source (v₀ 0) 1 (genericMap K ∘ r.1) ∧
      IntegralPoint (Y.first 1) r ∧ IntegralPoint (V.slow.first 1) r := by
  obtain ⟨x,b,p,f,g⟩ := generic_section H μ V
  have d : IsUnit (eval x (Y.first 1).base) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,map_value b]
    exact first_off V
  obtain ⟨a,r⟩ := isUnit_iff_exists_inv.mp d
  have t : eval x (Y.first 1).base * (a*PowerSeries.X) = PowerSeries.X := by
    rw [← mul_assoc,r,one_mul]
  refine ⟨(x,a*PowerSeries.X),p,integral_ratio b f d t,integral_ratio b g ?_ ?_⟩
  · rw [(V.slow.first_eq 1).base]
    exact d
  rw [(V.slow.first_eq 1).base]
  exact t
end
end EPI.Incidence.Coble.CenterMeet
