import EPI.SeamMixedAmbient

/-! All ten directions are defined and agree with the parametrized quartics on the entire admissible chart. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.PlaneBlowup
variable {r : Patch} {s : PatchIndex} {z w₀ v₀ : Fin 2 → K} {j₀ : Ten}

theorem outside (e : FieldOfDefinition →+* K) (j : Ten) {P : Fin 3 → K}
    (h : ¬ OnMark (point e) P) :
    FastSmooth.projected (site (point e) j) P ≠ 0 := by
  intro t
  have m := Parallel.of_scale ((projected_zero _ _).mp t)
  exact h ⟨ordered j,m.trans (fun r => one_ne_zero (congrFun r 0)) (mark_at e j)⟩

theorem other_site [CharZero K] (e : FieldOfDefinition →+* K) (d : j ≠ j₀) :
    FastSmooth.projected (site (point e) j) (planePoint (site (point e) j₀)) ≠ 0 := by
  intro t
  have k := (projected_zero _ _).mp t
  rw [show planePoint (site (point e) j₀) 0 = 1 from rfl,one_smul] at k
  exact d (sites_injective e (Prod.ext (congrFun k.symm 1) (congrFun k.symm 2)))

theorem bearing_ne [CharZero K] (j : Ten) (h : ¬ avoid e s z) :
    eval z ∘ bearing e s j ≠ 0 := by
  cases s with
  | plain r =>
    rw [bearing,offset_eval]
    exact outside e j h
  | over l i =>
    by_cases d : j = l
    · subst l
      rw [bearing_self]
      exact ray_ne _ _
    rw [bearing,ite_eq_right d,offset_eval,proj]
    by_cases k : z 0 = 0
    · rw [front_origin _ _ k]
      exact other_site e d
    exact outside e j fun v => h ⟨k,v⟩

theorem all_bearings (j : Ten) (h : v₀ ≠ 0) [CharZero K] (t : Match e v₀ s z) :
    Parallel (eval z ∘ bearing e s j) (angular e j v₀) := by
  have g : Parallel (eval z ∘ offset e s j) (angular e j v₀) := by
    obtain ⟨a,r⟩ := t.plane.scale (atPair_ne (opens e) (point_solves e) h)
    rw [offset_eval,r,project_scale,project_param,smul_smul]
    exact Parallel.of_scale rfl
  cases s with
  | plain p => exact g
  | over n i =>
    by_cases d : j = n
    · subst n
      rw [bearing_self]
      exact t.2
    rw [bearing,ite_eq_right d]
    exact g
end
end EPI.Incidence.Coble.MixedInverse
