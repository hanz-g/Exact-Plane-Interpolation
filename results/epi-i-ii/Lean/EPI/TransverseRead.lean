import EPI.TransverseShift

/-! The ordinary marked differential is read by taking the second coefficient of the translated tests, in the fixed compact packing. -/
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

theorem tests_read (v : Ten → D K × D K) (a : Div) (P : Bin (D K))
    (i : Row (ordersOf a)) :
    (Smoothing.tests a v P i).snd =
      changeTest (reducedSites v) a (MvPolynomial.map (residue K) P)
        (dual K P).snd (velocity v) i := by
  rw [Smoothing.tests,← (dual_coeff _ _).2,chain_sites,chain_rule]
  change (shift _ ((dual K P).snd + direction _ (dual K P).fst)).coeff _ = _
  rw [dual_fst]
  rfl

theorem decode_residue (X₀ z : Input → K) :
    (decode (vary X₀ z)).map (residue K) = decode X₀ := by
  rw [decode_map]
  rfl

theorem actual_residue (s : Data (D K)) (h : K) :
    reducedSites (actualSites s (jet h 0)) = actualSites (s.map (residue K)) h := by
  funext i
  by_cases d : i = 0
  · subst i
    simp only [reducedSites,actualSites,Function.update_self]
    rfl
  simp only [reducedSites,actualSites,Function.update_of_ne d]
  rfl

def assembleMotion (h : K) (X₀ z : Input → K) :=
  velocity (actualSites (decode (vary X₀ z)) (jet h 0))

def fastChange (h : K) (X₀ z : Input → K) :=
  (dual K (sectionAt (decode (vary X₀ z)) (jet h 0))).snd

theorem fastChange_degree (h : K) (X₀ z : Input → K) :
    (fastChange h X₀ z).totalDegree ≤ 67 :=
  (dual_degree _).trans (section_degree (raw_bound _) _)

theorem actual_read (h : K) (X₀ z : Input → K) (i : Row (ordersOf fast)) :
    (Smoothing.tests fast (actualSites (decode (vary X₀ z)) (jet h 0))
      (sectionAt (decode (vary X₀ z)) (jet h 0)) i).snd =
      changeTest (actualSites (decode X₀) h) fast (sectionAt (decode X₀) h)
        (fastChange h X₀ z) (assembleMotion h X₀ z) i := by
  rw [tests_read,actual_residue,section_map,decode_residue]
  rfl

end
end EPI.Incidence.Coble.Transverse
