import EPI.RigidityOne

/-! Joint geometric fiber with both sections unique and the exact two obstruction dimensions. No irreducibility assumption is used for the fast section. -/
namespace EPI.Incidence.Coble.Rigidity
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
variable {z z' : Cols → K}
variable {q₀ : LocalData K}

theorem slow_index (v : Ten → K × K) : finrank K (Coker v slow) = h0 v slow := by
  have k := coker_rank v slow (by decide)
  rw [show BiranII.tri (slow.1.toNat+1) = 28 by decide +kernel,
    show BiranII.jetLength (ordersOf slow) = 28 by decide +kernel] at k
  omega

def Rigid (π : Place T K L) (x : Point K) (v : Ten → L × L) :=
  CuspFiber π x v ∧ h0 v fast = 1 ∧ h0 v slow = 1 ∧
  finrank L (Coker v fast) = 10 ∧ finrank L (Coker v slow) = 1

theorem rigid [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F)))
    (b : Center (point e) (affine F) u w g) (q : Function.Injective σ)
    (t : Solution (base (point e) (affine F) u w g) y) :
    Rigid (seriesPlace q) (point e) (marks σ y) := by
  have c := (t.joint b q (affine_sextic e l).1 a).cusp
  obtain ⟨p,r⟩ := one e l a b q t
  exact ⟨c,p,c.slow_dim,r,(slow_index _).trans c.slow_dim⟩

theorem geometric_rigid [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v, Rigid (standard K) (point e) v := by
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,y,a,_,b,t,_⟩ := simultaneous e z
  exact ⟨_,rigid e z a b (generic_inj K) t⟩

theorem complex_rigid : ∃ v, Rigid (standard ℂ) (Marked.marked ℂ) v := geometric_rigid _

end
end EPI.Incidence.Coble.Rigidity
