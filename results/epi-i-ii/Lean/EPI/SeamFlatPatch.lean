import EPI.SeamFlatGuard

/-! One open of the underlying plane works simultaneously for both normal faces and all regular specializations in a chart. -/
namespace EPI.Incidence.Coble.SeamFlat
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

abbrev OpenRing (S : Expansion K m) (d : Bin K) (i : Face) :=
  Region (space i S) (divisor i S) (denominator d)

theorem Guard.flat (l : Guard S d₀) (p : residualBase S ≠ 0) (i : Face) :
    Module.Flat (PowerSeries K) (OpenRing S d₀ i) := by
  apply (specializes K).flat (surface_ne p i)
  rw [denominator_spec]
  exact l.test i

theorem Guard.clears (l : Guard S d₀) (p : residualBase S ≠ 0) (i : Face) :
    Clears (push (space i S) (divisor i S) (vertical K))
      (push (space i S) (divisor i S) (denominator d₀)) := by
  apply (specializes K).clears (surface_ne p i)
  rw [denominator_spec]
  exact l.test i

structure FlatPatch (S : Expansion K m) (d : Bin K) : Prop extends Guard S d where
  base_ne : residualBase S ≠ 0
  leading_ne : residualRows S 0 ≠ 0
  contains : ∀ z, regular S z → MvPolynomial.eval z d ≠ 0
  both : ∀ i, Module.Flat (PowerSeries K) (OpenRing S d i)

theorem patch_exists (p : regular S z) : ∃ d, FlatPatch S d := by
  obtain ⟨d,l⟩ := guard_exists (central_ne p) (row_ne p)
  exact ⟨d,l,central_ne p,row_ne p,fun _ w => l.avoids w,l.flat (central_ne p)⟩
end
end EPI.Incidence.Coble.SeamFlat
