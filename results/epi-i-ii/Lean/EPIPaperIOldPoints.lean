import EPIPaperIOldLines

/-! No extra old points and no hidden identifications. The extra point of the strict line is exactly the common point. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

theorem fast_unique {a b : Index × Option K} :
    SamePoint (fastWindow a) (fastWindow b) ↔ a = b := by
  refine ⟨fun h => ?_,fun g => g ▸ same_point_equiv.1 _⟩
  rcases a with ⟨_|r,x⟩ <;> rcases b with ⟨_|s,y⟩
  · cases x <;> cases y
    · rfl
    · contradiction
    · contradiction
    have p := present_same.mp h
    exact congrArg (fun v => (none,some v)) (congrFun p 0)
  · cases x <;> contradiction
  · cases y <;> contradiction
  obtain ⟨rfl,w⟩ := h
  exact congrArg (fun t => (some r,t)) (dir_eq.mp w)

theorem fast_all (p : OldPoint e (fast V)) : ∃ a, SamePoint (fastWindow a) p.val := by
  rcases p with ⟨p,c,u⟩
  change ∃ a, SamePoint (fastWindow a) p
  cases p with
  | first i z =>
    obtain ⟨rfl,rfl⟩ := (first_iff V i c).mp u
    exact ⟨(none,none),refl_line _⟩
  | old r i z =>
    obtain ⟨a,d⟩ := dir_normal (PlaneBlowup.ray i (z 1))
    exact ⟨(some r,a),rfl,d⟩
  | plane b =>
    have w := (plane_line V b).mp u
    cases b with
    | front p => exact (c.2 (on_origin (P:=planePoint p) e w c.1)).elim
    | center _ => exact (one_ne_zero w).elim
    | back z =>
      refine ⟨(none,some (z 0)),present_same.mpr ?_⟩
      funext i
      fin_cases i
      · rfl
      exact w.symm

def slowLine : Option K ≃ OldPoints e (slow V) :=
  Equiv.ofBijective (fun a => Quotient.mk _ (slowCoord V a)) (by
    refine ⟨fun _ _ h => dir_eq.mp (Quotient.exact h),fun q => ?_⟩
    refine Quotient.inductionOn q fun ⟨p,c,h⟩ => ?_
    obtain ⟨i,z,rfl⟩ := (slow_exactly V c).mp h
    obtain ⟨a,d⟩ := dir_normal (PlaneBlowup.ray i (z 1))
    exact ⟨a,Quotient.sound d⟩)

def fastLines [CharZero K] : Index × Option K ≃ OldPoints e (fast V) :=
  Equiv.ofBijective (fun a => Quotient.mk _ (fastCoord V a)) (by
    refine ⟨fun _ _ h => fast_unique.mp (Quotient.exact h),fun q => ?_⟩
    refine Quotient.inductionOn q fun p => ?_
    obtain ⟨a,d⟩ := fast_all V p
    exact ⟨a,Quotient.sound d⟩)

end
end EPI.Incidence.Coble.SpecialNode
