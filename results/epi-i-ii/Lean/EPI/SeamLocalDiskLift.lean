import EPI.SeamLocalDiskFinite

/-! Pass back from the two sliced equations to points on the finite chart without taking any quotient. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {i : Fin 2} {t r : K} {s : A} {E : Fin (m+1) → Bin K}

def FinitePoint (ρ : A →+* K) (z : Fin 2 → K) (t : K)
    (J : Bin A) (D : Fin (m+1) → Bin A) (h : A) (x : Fin 2 → A) (u : A) :=
  ρ ∘ x = z ∧ ρ u = t ∧ h*u = eval x J ∧ eval x (layerValue D u 1) = 0

def FinitePoints (ρ : A →+* K) (z : Fin 2 → K) (t : K)
    (J : Bin A) (D : Fin (m+1) → Bin A) (h : A) :=
  {p : (Fin 2 → A) × A // FinitePoint ρ z t J D h p.1 p.2}

def Lift (ρ : A →+* K) (t : K) := {a : A // ρ a = t}

theorem finite_slice (q : FinitePoint ρ z t J D h x u) (r : x i = a) :
    let y := ![u,x i.rev]
    ρ ∘ y = ![t,z i.rev] ∧ eval y (bridgeEq i a h J) = 0 ∧ eval y (cylinder i a D) = 0 := by
  subst a
  have f : ρ (x i.rev) = z i.rev := congrFun q.1 i.rev
  refine ⟨?_,?_,?_⟩
  · funext j
    fin_cases j
    · exact q.2.1
    exact f
  · simp only [bridgeEq,map_sub,freeze_value,map_mul,eval_C,eval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one,graft_eta,q.2.2.1,sub_self]
  simp only [cylinder_value,Matrix.cons_val_one,Matrix.cons_val_zero,graft_eta,q.2.2.2]

theorem finite_unslice (u : ρ a = z i) (p : ρ ∘ y = ![t,z i.rev])
    (b : eval y (bridgeEq i a h J) = 0) (c : eval y (cylinder i a D) = 0) :
    FinitePoint ρ z t J D h (graft i a (y 1)) (y 0) := by
  have d : ρ (y 1) = z i.rev := congrFun p 1
  rw [bridgeEq,map_sub,freeze_value,map_mul,eval_C,eval_X,sub_eq_zero] at b
  rw [cylinder_value] at c
  exact ⟨by rw [graft_map,u,d,graft_eta],congrFun p 0,b.symm,c⟩

def baseProjection (i : Fin 2) (p : FinitePoints ρ z t J D h) : Lift ρ (z i) :=
  ⟨p.val.1 i,congrFun p.property.1 i⟩

omit [CommRing A] in
theorem pair_inj (a : x i = y i) (b : (![u,x i.rev] : Fin 2 → A) = ![v,y i.rev]) :
    (x,u) = (y,v) := by
  have d : x i.rev = y i.rev := congrFun b 1
  exact Prod.ext (by conv_lhs => rw [← graft_eta i x]
                     rw [a,d,graft_eta]) (congrFun b 0)

end
end EPI.Incidence.Coble.LocalDisk
