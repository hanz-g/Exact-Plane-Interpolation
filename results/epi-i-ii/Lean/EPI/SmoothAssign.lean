import EPI.SmoothGlobal

/-! Arbitrary lists of truncated jets can be represented point by point. For a globally full system, one global polynomial then prescribes the requested change at any fixed set of point velocities. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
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
variable {z : Input → K} {dx : Motion K}

variable {j' : R L} {v' : Ten → L × L} {u' : Fin 2 → L} {w' : Levels → R L}
variable {dy : Levels → R K}


variable {dj : R K} {dw dg : Levels → R K} {a : Div}


theorem local_onto (v : Ten → K × K) (a : Div) : Function.Surjective (localJets v a) := by
  intro y
  let u : LocalData K := fun i => (shift (v i)).symm (inflate (ordersOf a) y i)
  refine ⟨u,?_⟩
  funext i
  change (shift (v i.1) (u i.1)).coeff (slot i.2) = y i
  rw [show shift (v i.1) (u i.1) = inflate (ordersOf a) y i.1 from
    AlgEquiv.apply_symm_apply _ _]
  exact congrFun (extract_inflate _ y) i

theorem jets_same {r t : LocalData K} (z : ∀ i, r i - t i ∈ markedIdeal (v i) ^ ordersOf a i) :
    localJets v a r = localJets v a t := by
  funext i
  have y := low (z i.1) (slot i.2) (by rw [slot_degree];exact i.2.1.isLt)
  rw [map_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero] at y
  exact y

theorem prescribe_full (l : Full v a) (f : R K) (dx : Motion K) (y : Values K a) :
    ∃ p : R K, p.totalDegree ≤ a.1.toNat ∧ changeTest v a f p dx = y := by
  obtain ⟨r,rfl⟩ := local_onto v a y
  obtain ⟨p,b,z⟩ := full_fill l (fun i => r i - direction (dx i) f)
  rw [mem_restrictTotalDegree] at b
  refine ⟨p,b,jets_same (fun i => ?_)⟩
  rw [Normal.derivative,show p + direction (dx i) f - r i =
    p - (r i - direction (dx i) f) by ring]
  exact z i

end
end EPI.Incidence.Coble.Smoothing
