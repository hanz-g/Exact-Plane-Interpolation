import EPI.VaryLine

/-! The moving first trace reads the actual unscaled variation with the auxiliary pencil parameter fixed to zero. -/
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


def Follows (A : Arc π) (x dx : Point K) (x' : Point L) :=
  ∀ i, Lead A (x i) (dx i) (x' i)

theorem Follows.pair (t : Follows A x dx x') : ChartPair π x x' := fun i => (t i).related

theorem Follows.line (t : Follows A x dx x') :
    Expansion A (old x 1 0) (variation x dx 0).val (old x' 1 0) := by
  choose z h l using t
  have b : A.first ∘ z = vary x dx := funext h
  have k : π.generic ∘ z = x' := funext l
  have g := dual_expansion A (rawOld z)
  rw [raw_map,raw_map,b,k,dual_old,raw_old] at g
  have r : (movingOld (vary x dx)).fst = old x 1 0 := origin_old x dx
  rw [r,← variation_zero] at g
  exact g

theorem differences_onto [CharZero K] (e : FieldOfDefinition →+* K) (z : Fin 11 → K) :
    ∃ dx, Unpaired (vary (point e) dx) ∧ differences (point e) (variation (point e) dx 0) = z := by
  obtain ⟨dx,a,h,b⟩ := all_rows e z 0
  have j : endpoint K (slowVariation a) = 0 := congrArg Prod.snd b
  rw [slow_formula,neg_eq_zero] at j
  subst a
  exact ⟨dx,h,congrArg Prod.fst b⟩

theorem Follows.read {dr dy : Levels → R K} (t : Follows A x dx x')
    (b : Reading x f dy dr) (q : Expansion A (old x 1 0) (dr 0) (old x' 1 0)) :
    Response x f dy (differences x (variation x dx 0)) := by
  refine ⟨dr,b,congrArg _ (Subtype.ext ?_)⟩
  exact expansion_unique q t.line

end
end EPI.Incidence.Coble.Deform
