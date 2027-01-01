import EPI.SeamLabelFrame

/-! A common change of lift shears the frame and fixes its first column. -/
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

theorem hit_shift (d : residualBase S ≠ 0)
    (s : T.base = S.base + g * C PowerSeries.X)
    (c : whole T = whole S) (e : eval z (residualBase S) = 0) :
    hit S z a₀ b₀ ↔ hit T z (a₀ + residue z g*b₀) b₀ := by
  have r : Transition T S (RingHom.id _) 1 g 1 :=
    ⟨rfl,by rw [RingHom.id_apply,one_mul,s],by rw [RingHom.id_apply,one_mul,c],d⟩
  have j : eval z (residualBase T) = 0 := by
    change residue z T.base = 0
    rw [s,map_add,map_mul,residue_parameter,mul_zero,add_zero]
    exact e
  have o : IsUnit (residue z 1) := isUnit_one.map _
  have t := (r.test (u:=a₀) (v:=b₀) o o).symm
  rwa [RingHom.comp_id,map_one,one_mul,at_model j,at_model e] at t

theorem rebase_frame (d : residualBase D ≠ 0) (m : E.base = D.base)
    (n : E'.base = D'.base) (f : residualBase D' = residualBase D)
    (c : genericOf D' = genericOf D) (s : genericOf E' = genericOf E)
    (w : eval z (residualBase D) = 0) (p : Framed e D' E' z ν M) :
    ∃ N, Framed e D E z ν N := by
  obtain ⟨g,k⟩ := SlowContacts.divide_parameter f
  have h := MvPolynomial.map_injective (genericMap K) (generic_inj K)
    (show MvPolynomial.map (genericMap K) (whole D') = _ from c)
  have t := MvPolynomial.map_injective (genericMap K) (generic_inj K)
    (show MvPolynomial.map (genericMap K) (whole E') = _ from s)
  have b : residualBase E = residualBase D := by rw [residualBase,m];rfl
  refine ⟨precompose M 1 (residue z g) one_ne_zero,?_,?_,?_⟩
  · apply p.toLabels.pull
    · intro a v
      rw [one_mul]
      exact hit_shift d k h w
    intro a v
    rw [one_mul]
    exact hit_shift (by rw [b];exact d) (by rw [n,m];exact k) t (by rw [b];exact w)
  · exact (mul_one _).trans p.axis_eq
  exact (mul_one _).trans p.quad_eq
end
end EPI.Incidence.Coble.LabelFrame
