import EPI.SeamPlaneOverlapResult

/-! Evaluate a homogeneous equation on a normal line of the special fiber. A change of lift translates the first coordinate by a multiple of the second. -/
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

def residue (z : Fin 2 → K) : Plane K →+* K :=
  (eval z).comp (MvPolynomial.map PowerSeries.constantCoeff)

def hit (S : Expansion K m) (z : Fin 2 → K) (a b : K) :=
  atPair a b (fiberAt z (residualRows S)) = 0

theorem residue_parameter (z : Fin 2 → K) : residue z (C PowerSeries.X) = 0 := by
  rw [residue,RingHom.comp_apply,map_C,eval_C,PowerSeries.constantCoeff_X]

theorem at_model (e : eval z (residualBase S) = 0) (a b : K) :
    ModelPoint S (residue z) a b ↔ hit S z a b := by
  have d : residue z S.base = 0 := e
  have q : MvPolynomial.map (residue z) (Seam.polynomial S.layer) = fiberAt z (residualRows S) := by
    simp only [Seam.polynomial,map_sum,binary_monomial,map_mul,map_pow,map_C,map_X,
      fiberAt,residualRows,Function.comp_apply,residue,RingHom.comp_apply]
  simp only [ModelPoint,Locus,On,Vanishes,residue_parameter,d,zero_mul,true_and,q,hit]

theorem transfer (d : residualBase S ≠ 0)
    (s : T.base = S.base + g * C PowerSeries.X)
    (c : whole T = whole S) (e : eval z (residualBase S) = 0) (p : hit S z a₀ b₀) :
    hit T z (a₀ + residue z g*b₀) b₀ := by
  have r : Transition T S (RingHom.id _) 1 g 1 :=
    ⟨rfl,by rw [RingHom.id_apply,one_mul,s],by rw [RingHom.id_apply,one_mul,c],d⟩
  have j : eval z (residualBase T) = 0 := by
    change residue z T.base = 0
    rw [s,map_add,map_mul,residue_parameter,mul_zero,add_zero]
    exact e
  have o : IsUnit (residue z 1) := isUnit_one.map _
  have t := (r.test (u:=a₀) (v:=b₀) o o).mpr ((at_model e _ _).mpr p)
  rwa [RingHom.comp_id,map_one,one_mul,at_model j] at t

end
end EPI.Incidence.Coble.CenterMeet
