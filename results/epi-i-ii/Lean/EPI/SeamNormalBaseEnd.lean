import EPI.SeamNormalBaseMatch

/-! On every admissible chart the same two rows represent the inverse morphism. -/
namespace EPI.Incidence.Coble.NormalBase
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.PlaneBlowup
variable {K : Type*} [Field K] {e : FieldOfDefinition →+* K} {x : Point K}
variable {i k l : Fin 2} {u v z w : Fin 2 → K} {P B : Fin 3 → K}
variable {j : Ten} {n : Node} {b : Bool} {F : H 3 K} {p : K × K}
variable {f : H 2 K} {q : Fin 2 → H 3 K} {a c : K}

variable {Q : Quartics (point e)}
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastContacts
variable {r : Patch}
variable {s : PatchIndex}

theorem at_end [CharZero K] (g : u ≠ 0) (h : z 0 = 0)
    (m : Match e u (.over j i) z) :
    ∃ b c, c ≠ (0:K) ∧ u = c • param (point e) j b ∧ Represents (tangent (point e) j b) i z := by
  have q := m.1
  rw [front_origin _ _ h] at q
  have t := q.symm.trans (show planePoint (site (point e) j) ≠ 0 from
    fun r => one_ne_zero (congrFun r 0)) (mark_at e j)
  obtain ⟨b,l⟩ := (mark_fiber (opens e) (point_solves e) g (ordered j)).mp t
  obtain ⟨c,r⟩ := l.scale (param_ne (point e) j b)
  have k : c ≠ 0 := fun w => g (by rw [r,w,zero_smul])
  refine ⟨b,c,k,r,(end_match e h j i b).mp ?_⟩
  have d := m.scale c⁻¹
  rw [r,inv_smul_smul₀ k] at d
  exact d

theorem match_read [CharZero K] (Q : Quartics (point e)) (g : u ≠ 0)
    (h : ¬ avoid e s z) (m : Match e u s z) : Encodes (values (rows Q s) z) u := by
  cases s with
  | plain r => exact ordinary_read Q g (z:=z) (r:=r) h m
  | over j i =>
    by_cases t : z 0 = 0
    · obtain ⟨b,c,k,r,w⟩ := at_end g t m
      rw [r]
      exact (exceptional_read Q w).scale k
    exact away_read Q g t (fun v => h ⟨t,v⟩) m.1
end
end EPI.Incidence.Coble.NormalBase
