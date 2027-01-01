import EPI.VaryQuotient

/-! A single moving configuration and one fixed-layer correction suffice for every target in the entire 1222-dimensional space of plane jets. -/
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

variable {F : H 3 K} {U : Fin 2 → K} {U' : Fin 2 → L}
variable {dy : Levels → R K} {v' : Ten → L × L}

variable [CharZero K] [IsAlgClosed K] [CharZero L] {σ : PowerSeries K →+* L}


theorem geometric_charZero (K : Type*) [Field K] [CharZero K] : CharZero (Geometric K) := by
  let ρ : K →+* Geometric K := (genericMap K).comp PowerSeries.C
  exact ⟨fun a b h => Nat.cast_injective (R:=K) (ρ.injective (by simpa only [map_natCast] using h))⟩

theorem supply (e : FieldOfDefinition →+* K) (z : Equation (point e) F)
    (u : Aligned (point e) (direction U (affine F))) (b : Seed (point e) w r)
    (h : Jets (affine F) (direction U (affine F)) w g) :
    Supplies (point e) (direction U (affine F)) ⊤ := by
  let := geometric_charZero K
  intro q
  obtain ⟨_,_,_,_,dy,_,t⟩ := prescribed (generic_inj K) e z u b h q
  exact ⟨dy,Submodule.mem_top,t⟩

theorem decompose (a : Function.Injective σ)
    (e : FieldOfDefinition →+* K) (z : Equation (point e) F)
    (u : Aligned (point e) (direction U (affine F))) (b : Seed (point e) w r)
    (h : Jets (affine F) (direction U (affine F)) w g) (y : Outputs K) :
    ∃ v' j' U' w' dy, Change (seriesArc a) (σ.comp PowerSeries.C) (point e)
      (affine F) U w g v' j' U' w' dy ∧
      ∃ c : Fixed (site (point e)), readRows sizes dy +
        fixedMap (site (point e)) (affine F) (direction U (affine F)) c = y := by
  let f := direction U (affine F)
  let D := space (point e) (affine F) f
  have t := supply e z u b h
  let χ := identification e z u t
  obtain ⟨v',j',U',w',dy,k,l⟩ := prescribed a e z u b h (χ (D.mkQ y))
  have eq := χ.injective (on_response e z u t l)
  have q : y - readRows sizes dy ∈ D := by
    apply (Submodule.Quotient.eq _).mp
    exact eq.symm
  obtain ⟨c,j⟩ := q
  refine ⟨_,_,_,_,_,k,c,?_⟩
  rw [j,add_sub_cancel]

theorem onto (e : FieldOfDefinition →+* K) (z : Equation (point e) F) :
    ∃ (U : Fin 2 → K) (w g : Levels → R K), Aligned (point e) (direction U (affine F)) ∧
      Stack (point e) w ∧ Jets (affine F) (direction U (affine F)) w g ∧
      ∀ y : Outputs K, ∃ v' j' U' w' dy,
        Change (seriesArc (generic_inj K)) ((genericMap K).comp PowerSeries.C) (point e)
          (affine F) U w g v' j' U' w' dy ∧
        ∃ c : Fixed (site (point e)), readRows sizes dy +
          fixedMap (site (point e)) (affine F) (direction U (affine F)) c = y := by
  let := geometric_charZero K
  obtain ⟨U,u⟩ := align e z
  obtain ⟨w,r,b⟩ := seed e
  obtain ⟨s,g,h,_⟩ := (center_iff e (Seam.node e z) u).mpr ⟨_,b⟩
  exact ⟨U,w,g,u,s,h,decompose (generic_inj K) e z u b h⟩

end
end EPI.Incidence.Coble.Deform
