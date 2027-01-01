import EPI.VaryOpen

/-! Prescribe all eleven infinitesimal changes in the pairing and integrate them as unpaired coordinates in a field of Laurent series or any extension. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}

variable {T B : Type*} [CommRing T] [CommRing B] {dx : Point K}


theorem unpaired_map (ρ : T →+* B) {z : Point T} (t : Unpaired z) :
    Unpaired (ρ ∘ z) := by
  intro i
  rw [← value_map,Function.comp_apply,t i,map_zero]

theorem curve {σ : PowerSeries K →+* L} (a : Function.Injective σ)
    (e : FieldOfDefinition →+* K) (t : Unpaired (vary (point e) dx)) :
    ∃ x' : Point L, Unpaired x' ∧ Follows (seriesArc a) (point e) dx x' := by
  obtain ⟨z,b,_,k⟩ := Implicit.realize_unpaired e t
  exact ⟨σ ∘ z,unpaired_map _ b,fun i => ⟨z i,congrFun k i,rfl⟩⟩

theorem free_curve [CharZero K] {σ : PowerSeries K →+* L} (a : Function.Injective σ)
    (e : FieldOfDefinition →+* K) (z : Fin 11 → K) :
    ∃ (dx : Point K) (x' : Point L), Unpaired x' ∧ Follows (seriesArc a) (point e) dx x' ∧
      differences (point e) (variation (point e) dx 0) = z := by
  obtain ⟨d,t,y⟩ := differences_onto e z
  obtain ⟨x',q,l⟩ := curve a e t
  exact ⟨d,x',q,l,y⟩

end
end EPI.Incidence.Coble.Deform
