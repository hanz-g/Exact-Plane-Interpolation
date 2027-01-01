import EPI.TransverseAssembly

/-! Put the desired first-order residuals into the last layer and require every other jet to vanish. These formulas are valid before reduction to fields. -/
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

def localize (v : Ten → A × A) (P : Bin A) (i : Ten) :=
  Smoothing.atPoint (markCoordinate (v i)) P

def prescription (D₀ : Ten → Bin A) : Output → A :=
  Sum.elim (Sum.elim 0 (fun i =>
    pack (ordersOf (Seam.layer (i.1.val+1) 0) i.2.1) (terminal (D₀ i.2.1) i.1.succ) i.2.2))
    (extract Seam.sizes (terminal (D₀ 0)))

theorem point_zero (v : Ten → A × A) (P : Bin A) (a : Div) :
    Smoothing.tests a v P = 0 ↔ ∀ i, Low (ordersOf a i) (localize v P i) := by
  simp only [low_eq]
  constructor
  · intro t i
    exact funext fun k => congrFun t ⟨i,k⟩
  intro t
  exact funext fun i => congrFun (t i.1) i.2

theorem on_sextic (r : b.total h = prescription D₀) (i) :
    Low 2 (localize b.sites b.sextic i) := by
  have e : Smoothing.tests J b.sites b.sextic = 0 := funext fun k => congrFun r (.inl (.inl k))
  exact (point_zero _ _ _).mp e i

theorem on_layers (r : b.total h = prescription D₀) {j : Ten} (l : j ≠ 0) (i : Levels) :
    Low (2*i.val-1) (localize b.sites (b.layers i) j - terminal (D₀ j) i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Low]
  have y : ordersOf (Seam.layer (i.val+1) 0) j = 2*i.succ.val-1 := by
    simp only [Seam.layer,systemClass,ordersOf,ite_eq_right l,Int.toNat_natCast,Fin.val_succ]
  rw [← y,low_eq]
  funext k
  rw [pack,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,Pi.zero_apply,sub_eq_zero]
  exact congrFun r (.inl (.inr ⟨i,j,k⟩))

theorem on_rows (r : b.total h = prescription D₀) (i : Levels) :
    Low (1+2*i.val) (b.rows h i - terminal (D₀ 0) i) := by
  rw [low_eq]
  funext k
  rw [pack,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,Pi.zero_apply,sub_eq_zero]
  exact congrFun r (.inr ⟨i,k⟩)

end
end EPI.Incidence.Coble.Transverse
