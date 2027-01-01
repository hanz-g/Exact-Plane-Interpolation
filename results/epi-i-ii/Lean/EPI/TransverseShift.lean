import EPI.TransverseDual

/-! Chain rule for an ordinary point moving at arbitrary velocity over a dual-number base. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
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
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {Q : Bin A} {W G : Levels → Bin A}
variable {D₀ : Ten → Bin A}
open Deform
variable {p' : Bin (D K)}

def linearShift (a : K × K) (u : Fin 2 → K) : D (Bin K) →+* D (Bin K) where
  toFun P := jet (shift a P.fst) (shift a (P.snd + direction u P.fst))
  map_zero' := by simp [direction]
  map_one' := by
    simp [direction]
    rfl
  map_add' P Q := by
    apply TrivSqZeroExt.ext
    · simp
    simp [direction,mul_add,sum_add_distrib]
    abel
  map_mul' P Q := by
    rw [jet_mul]
    apply TrivSqZeroExt.ext
    · simp
    simp [direction_mul]
    ring

theorem chain_rule (a : K × K) (u : Fin 2 → K) (P : Bin (D K)) :
    dual K (Smoothing.atPoint (vary (markCoordinate a) u) P) = linearShift a u (dual K P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [atPoint_C,dual_C]
    change _ = jet (shift a (C c.fst)) (shift a (C c.snd + direction u (C c.fst)))
    simp [direction,dc,shift_C]
  | add f g l r => simp only [map_add,l,r]
  | mul_X f i b =>
    rw [map_mul,atPoint_X,map_mul,b,map_add,dual_X,dual_C,map_mul,dual_X,map_mul]
    congr 1
    have q : direction u (X i) = C (u i) := by
      fin_cases i <;> simp [direction,pderiv_X,Pi.single_apply]
    change _ = jet (shift a (X i)) (shift a (0 + direction u (X i)))
    rw [q,zero_add,shift_X,shift_C]
    exact TrivSqZeroExt.ext rfl (zero_add _)

def reducedSites (v : Ten → D K × D K) : Ten → K × K :=
  fun i => ((v i).1.fst,(v i).2.fst)

def velocity (v : Ten → D K × D K) : Motion K :=
  fun i j => (markCoordinate (v i) j).snd

theorem chain_sites (w : Ten → D K × D K) (i : Ten) :
    markCoordinate (w i) = vary (markCoordinate (reducedSites w i)) (velocity w i) := by
  funext k
  fin_cases k <;> rfl

end
end EPI.Incidence.Coble.Transverse
