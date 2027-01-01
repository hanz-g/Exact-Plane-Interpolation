import EPI.SeamLocalDiskPlane

/-! Local smoothness test on all three kinds of fast patches, not just at the attachments. -/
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

variable [CharZero K] [IsAlgClosed K]

theorem plane_regular (e : FieldOfDefinition →+* K) (s : Seed (point e) W R₀)
    (l : Equation (point e) F) (h : ¬ OnMark (point e) (present z)) :
    RegularAt z (lastPlane K F) (lastLayers W) := by
  have n : present z ≠ 0 := fun k => one_ne_zero (congrFun k 2 : (1:K) = 0)
  have a := ordinary_regular e s l h n
  have y : lastLayers W 0 = X 1 := by
    rw [lastLayers,Function.comp_apply,sheet_zero s.base,last_X]
    rfl
  refine ⟨?_,fun p => a.base (last_lift l.degree p),?_,?_⟩
  · rw [y]
    intro p
    have b := p.2 1
    simp at b
  · rw [y]
    exact plane_trans e l
  intro p
  rw [last_fiber]
  rw [last_eval] at p
  exact a.finite p

structure FastRegular (T : FastContacts.Family e v q) : Prop where
  plane : ∀ z, ¬ OnMark (point e) (present z) → regular T.line z
  old : ∀ r i z, z 0 = 0 → regular (T.old r i) z
  first : ∀ i z, z 0 = 0 → regular (T.first i) z

theorem fast_regular (h : FastContacts.Simultaneous e v q s P T) : FastRegular T := by
  obtain ⟨F,u,W,G,R,l,a,d,k,c⟩ := h.limit
  constructor
  · intro z b
    change RegularAt z (specialBase T.line) (specialLayers T.line)
    rw [c.plane_base,c.plane_layers]
    exact plane_regular e d l b
  · intro r i z b
    change RegularAt z (specialBase (T.old r i)) (specialLayers (T.old r i))
    rw [c.old_base,c.old_layers]
    exact old_regular e d l _ (FastCurve.index_ne r) i z b
  intro i z b
  change RegularAt z (specialBase (T.first i)) (specialLayers (T.first i))
  rw [c.first_base,c.first_layers]
  exact first_regular e d a l k.jets i z b

end
end EPI.Incidence.Coble.LocalDisk
