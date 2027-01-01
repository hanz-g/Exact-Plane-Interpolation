import EPI.SeamLocalDiskAffine

/-! Returning to the original affine plane and the unhomogenized equations. -/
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
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

variable {P : Fin 2 → Geometric K} {s : Bin (Geometric K)}
variable {N : SlowContacts.Atlas T s}

theorem affine_fiber (s : Seed x₀ W R₀) (p : K × K) :
    fiberAt (markCoordinate p) W = fiberAt (planePoint p) (sheets W) := by
  unfold fiberAt
  congr 1
  funext j
  obtain ⟨_,L,h,k,_⟩ := s.plane j
  rw [sheets,← k,recover_form h,affine_value]

theorem affine_regular [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (l : Equation (point e) F)
    (h : ¬ OnMark (point e) (planePoint p)) :
    RegularAt (markCoordinate p) (affine F) W := by
  have n : planePoint p ≠ 0 := fun k => one_ne_zero (congrFun k 0 : (1:K) = 0)
  have t := ordinary_regular e s l h n
  refine ⟨?_,fun b => t.base (ordinary_lift l.degree b),?_,?_⟩
  · rw [s.base]
    intro b
    have y := b.2 0
    simp at y
  · rw [s.base]
    exact ordinary_trans e l h
  intro b
  rw [affine_value] at b
  rw [affine_fiber s]
  exact t.finite b

theorem main_expansion (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) :
    ∃ S, Realizes S (affine F) W (fastForm (genericMap K) y) := by
  have r := p.lifted k (generic_inj K)
  refine realize_stack (of_coeff r.special) (fun j => of_coeff (r.plane j)) ?_
  rfl

end
end EPI.Incidence.Coble.LocalDisk
