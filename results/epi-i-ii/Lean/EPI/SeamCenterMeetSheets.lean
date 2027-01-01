import EPI.SeamCenterMeetOrigins

/-! The sheet comparison is the same on all three projective charts. Disjointness on the bridge is a single evaluation on the common homogeneous fiber. -/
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

def projected (W : Levels → Bin K) (i : Patch) := PlaneOverlap.dehom K i ∘ sheets W

theorem projected_stack (i : Patch) (F : H 3 K) (t : K) (W : Levels → Bin K) :
    PlaneOverlap.dehom K i (stack F t (sheets W)) =
      stack (PlaneOverlap.dehom K i F) t (projected W i) := by
  simp only [stack,eval_poly,map_sum,map_mul,map_pow,PlaneOverlap.dehom_C,projected,Function.comp_apply]

theorem dehom_link {G : H 3 (Geometric K)} (l : Linked (standard K) F₀ G) (i : Patch) :
    Linked (standard K) (PlaneOverlap.dehom K i F₀) (PlaneOverlap.dehom _ i G) := by
  obtain ⟨P,rfl,rfl⟩ := l
  exact ⟨PlaneOverlap.dehom _ i P,PlaneOverlap.dehom_map _ _ _,PlaneOverlap.dehom_map _ _ _⟩

theorem dehom_value (i : Patch) (F : H 3 K) (z : Fin 2 → K) :
    eval z (PlaneOverlap.dehom K i F) = eval (vector z i) F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [PlaneOverlap.dehom_C,eval_C,eval_C]
  | add F G a b => rw [map_add,map_add,a,b,map_add]
  | mul_X F j a =>
    rw [map_mul,map_mul,a,map_mul,eval_X,PlaneOverlap.dehom_X]
    cases i <;> fin_cases j <;> simp [PlaneOverlap.coordinate,vector]

theorem sheet_fiber (i : Patch) (z : Fin 2 → K) (W : Levels → Bin K) :
    fiberAt z (projected W i) = fiberAt (vector z i) (sheets W) := by
  simp only [fiberAt,projected,Function.comp_apply,dehom_value]

theorem chart_not_zero (i : Patch) (z : Fin 2 → K) : vector z i ≠ 0 := by
  intro h
  have a : vector z i (PlaneOverlap.axis i) = 1 := by cases i <;> rfl
  exact one_ne_zero (a.symm.trans (congrFun h _))

end
end EPI.Incidence.Coble.CenterMeet
