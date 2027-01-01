import EPI.FastContactsPatch

/-! Simultaneous equations for every chart, with a biconditional at each possible seam contact and the correct attachment label. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

variable {α β γ : Label} {S : Expansion K 11}

structure LinePiece (x : Point K) (q : Bin (Geometric K)) (S : Expansion K 11) : Prop where
  equation : genericEquation S = lineCurve q
  points : ∀ k, Attached x S (lineSpot x k) (k.castAdd 18)
  exhaustive : ∀ z, AtContact PowerSeries.constantCoeff z S.base S.layer ↔ ∃ k, z = lineSpot x k

structure OldPiece (e : FieldOfDefinition →+* K) (r : Fin 9) (i : Fin 2)
    (v : Ten → Geometric K × Geometric K) (q : Bin (Geometric K)) (S : Expansion K 11) : Prop where
  equation : genericEquation S = oldCurve v q (indexOf r) i
  points : ∀ b z, Represents (oldVector e r b) i z →
    Attached (point e) S z (Image.label (r,b))
  exhaustive : ∀ z, (z 0 = 0 ∧ AtContact PowerSeries.constantCoeff z S.base S.layer) ↔
    ∃! b, Represents (oldVector e r b) i z

structure FirstPiece (x : Point K) (i : Fin 2) (v : Ten → Geometric K × Geometric K)
    (q : Bin (Geometric K)) (S : Expansion K 11) : Prop where
  equation : genericEquation S = firstCurve v q i
  empty : ∀ z, z 0 = 0 → eval z (specialBase S) = 0 → eval z (specialLayers S 0) ≠ 0
  frames : ∀ z, z 0 = 0 → eval z (specialBase S) = 0 →
    ∃ b M, Ruling x (branch x (none,b)) (fiberAt z (specialLayers S)) M

theorem line_piece [CharZero K]
    (l : Equation (point e) F) (s : Seed (point e) W R₀)
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) :
    ∃ S, specialBase S = lastPlane K F ∧ specialLayers S = lastLayers W ∧
      LinePiece (point e) (fastForm (genericMap K) y) S := by
  obtain ⟨S,t⟩ := plane_family e l k p
  have h : lastLayers W 0 = X 1 := by
    rw [lastLayers,Function.comp_apply,sheet_zero s.base,last_X]
    rfl
  refine ⟨S,t.1,funext t.2.1,t.2.2,fun j => attached_of t ?_ (line_ruling e s j),fun z => ?_⟩
  · rw [h]
    exact (line_contact e l _).mpr ⟨j,rfl⟩
  · rw [AtContact,t.1,t.2.1,h]
    exact line_contact e l _

theorem old_piece [CharZero K] [IsAlgClosed K]
    (l : Equation (point e) F) (s : Seed (point e) W R₀)
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) (r : Fin 9) (i : Fin 2) :
    ∃ S, specialBase S = strict (site (point e) (indexOf r)) i 2 (affine F) ∧
      specialLayers S = oldLayer (site (point e) (indexOf r)) i W ∧
      OldPiece e r i (marks (genericMap K) y) (fastForm (genericMap K) y) S := by
  obtain ⟨S,t⟩ := old_family e k p (index_ne r) i
  refine ⟨S,t.1,funext t.2.1,t.2.2,fun b z d => attached_of t ?_ (old_ruling e s d),fun z => ?_⟩
  · exact ((old_contact l s r i z).mpr
      ⟨b,d,fun _ f => represented_unique (old_separated e r) f d⟩).2
  · rw [AtContact,t.1,t.2.1]
    exact old_contact l s _ _ _

theorem first_piece [CharZero K] [IsAlgClosed K]
    (l : Equation (point e) F) (s : Seed (point e) W R₀)
    (a : Aligned (point e) (direction u (affine F)))
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) (i : Fin 2) :
    ∃ S, specialBase S = strict (0,0) i 2 (affine F) ∧
      specialLayers S = firstLayer i (recentered F u W G₀) ∧
      FirstPiece (point e) i (marks (genericMap K) y) (fastForm (genericMap K) y) S := by
  obtain ⟨S,t⟩ := first_family e k p i
  obtain ⟨b,h,w⟩ := realized t
  refine ⟨S,b,h,w,?_,?_⟩
  · rw [b,h]
    exact fun _ => no_first l k
  · rw [b,h]
    exact fun _ => first_ruling e s l a k

end
end EPI.Incidence.Coble.FastContacts
