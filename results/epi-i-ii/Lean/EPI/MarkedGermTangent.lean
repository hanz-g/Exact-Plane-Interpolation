import EPI.MarkedGermCoordinates

/-! The derivatives in the normalized incidence chart are the two original marked jet differentials plus the indicated coordinate functionals. -/
namespace EPI.Incidence.Coble.Germ
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {dx : Motion K} {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}
variable {Z V : Variables → K} {H : Chart}

open Deform


def motion (z : Variables → K) : Motion K := fun i r => z (.inl (i,r))

theorem primal_unpack (x y : Column n → K) :
    MvPolynomial.map (Transverse.residue K) (Seam.unpack (vary x y)) = Seam.unpack x := by
  rw [unpack_map]
  rfl

theorem slope_unpack (x y : Column n → K) :
    (dual K (Seam.unpack (vary x y))).snd = Seam.unpack y := by
  ext d
  rw [(dual_coeff _ _).2]
  rcases lt_or_ge d.degree n with t|t
  · obtain ⟨i,rfl⟩ := slot_exists t
    change (pack n (Seam.unpack (vary x y)) i).snd = pack n (Seam.unpack y) i
    rw [pack_unpack,pack_unpack]
    rfl
  rw [outside _ t,outside _ t]
  rfl

theorem varied_marks (x z : Variables → K) :
    reducedSites (marksOf (vary x z)) = marksOf x ∧
    velocity (marksOf (vary x z)) = motion z := by
  refine ⟨rfl,?_⟩
  funext i k
  fin_cases k <;> rfl

def derivative (H : Chart) (x : Variables → K) := Implicit.differential (equations H) x

theorem deriv_read (H : Chart) (x z : Variables → K) (i : Conditions) :
    derivative H x z i = (read H (vary x z) i).snd := by
  rw [← evaluate H _ 0,Implicit.formula]
  rfl

theorem fast_test (H : Chart) (x z : Variables → K) (i : FRow) :
    derivative H x z (.inl i) =
      changeTest (marksOf x) fast (fastOf x) (fastOf z) (motion z) i := by
  rw [deriv_read]
  change (Smoothing.tests fast (marksOf (vary x z)) (fastOf (vary x z)) i).snd = _
  have d : fastOf (vary x z) = Seam.unpack (n:=68)
      (vary (fun i => x (.inr (.inl i))) (fun i => z (.inr (.inl i)))) := rfl
  rw [tests_read,(varied_marks ..).1,(varied_marks ..).2,d,primal_unpack,slope_unpack]
  rfl

theorem slow_test (H : Chart) (x z : Variables → K) (i : SRow) :
    derivative H x z (.inr (.inl i)) =
      changeTest (marksOf x) slow (slowOf x) (slowOf z) (motion z) i := by
  rw [deriv_read]
  change (Smoothing.tests slow (marksOf (vary x z)) (slowOf (vary x z)) i).snd = _
  have d : slowOf (vary x z) = Seam.unpack (n:=7)
      (vary (fun i => x (.inr (.inr i))) (fun i => z (.inr (.inr i)))) := rfl
  rw [tests_read,(varied_marks ..).1,(varied_marks ..).2,d,primal_unpack,slope_unpack]
  rfl

theorem fixed_test (H : Chart) (x z : Variables → K) (i : FixedRow) :
    derivative H x z (.inr (.inr i)) = z (H.fixed i) := by rw [deriv_read];rfl

end
end EPI.Incidence.Coble.Germ
