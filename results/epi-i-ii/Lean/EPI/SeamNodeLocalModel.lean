import EPI.SeamNodeLocalEquations

/-! Formal coordinates at a simple seam contact on the strict curve. Fixing any factorization of the base parameter determines the other two coordinates uniquely. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

structure Contact (z : Fin 2 → K) (f g : Bin K) : Prop where
  on_base : eval z f = 0
  on_lead : eval z g = 0
  trans : Independent z f g

def AtContact (ρ : A →+* K) (z : Fin 2 → K) (J : Bin A) (D : Fin (m+1) → Bin A) :=
  Contact z (MvPolynomial.map ρ J) (MvPolynomial.map ρ (D 0))

def SeamPoint (ρ : A →+* K) (z : Fin 2 → K) (J : Bin A) (D : Fin (m+1) → Bin A)
    (h : A) (x : Fin 2 → A) (v : A) :=
  ρ ∘ x = z ∧ ρ v = 0 ∧ eval x J * v = h ∧ eval x (layerValue D 1 v) = 0

def Node (ρ : A →+* K) (h : A) := {p : A × A // ρ p.1 = 0 ∧ ρ p.2 = 0 ∧ p.1*p.2 = h}
def Points (ρ : A →+* K) (z : Fin 2 → K) (J : Bin A) (D : Fin (m+1) → Bin A) (h : A) :=
  {p : (Fin 2 → A) × A // SeamPoint ρ z J D h p.1 p.2}

theorem at_zero (D : Fin (m+1) → Bin A) (b : ρ v = 0) :
    MvPolynomial.map ρ (layerValue D 1 v) = MvPolynomial.map ρ (D 0) := by
  rw [layer_map,map_one,b,layer_center]
  rfl

theorem eliminate (l : Thick ρ al) (t : AtContact ρ z J D)
    (a : ρ u = 0) (b : ρ v = 0) :
    ∃! x, ρ ∘ x = z ∧ eval x J = u ∧ eval x (layerValue D 1 v) = 0 := by
  refine inverse l ?_ (a.trans t.on_base.symm) ?_
  · rw [at_zero D b]
    exact t.trans
  · rw [map_zero,at_zero D b,t.on_lead]

def project (t : AtContact ρ z J D) (p : Points ρ z J D h) : Node ρ h :=
  ⟨(eval p.val.1 J,p.val.2),
    (map_value p.property.1 J).trans t.on_base,p.property.2.1,p.property.2.2.1⟩

end
end EPI.Incidence.Coble.NodeLocal
