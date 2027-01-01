import EPI.TransversePrescribe

/-! Eliminate all twelve auxiliary rows without division in the coefficient ring. This is the comparison needed over the dual numbers. -/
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

def actualSites (b : Data A) (h : A) := Function.update b.sites 0 (move h b.velocity)
def sectionAt (b : Data A) (h : A) := combineAt b.sextic h b.layers

theorem exact_residuals (o : b.sites 0 = (0,0)) (l : b.aux 0 = 0)
    (r : b.total h = prescription D₀) (i : Ten) :
    Low (ordersOf fast i) (localize (actualSites b h) (sectionAt b h) i -
      D₀ i * C h ^ 11) := by
  by_cases k : i = 0
  · subst i
    have p := on_sextic r 0
    have x : markCoordinate ((0,0) : A × A) = 0 := by funext k;fin_cases k <;> rfl
    rw [localize,o,x,atPoint_zero] at p
    rw [localize,actualSites,Function.update_self,sectionAt,moving_identity _ _ l]
    exact propagate (n:=23) p (fun i => 1+2*i) h (on_rows r)
      (by intro i;have := BiranII.rev_total i;omega)
  have y : ordersOf fast i = 21 := by simp [fast,systemClass,ordersOf,k]
  rw [y,localize,actualSites,Function.update_of_ne k,sectionAt,combineAt_translate]
  exact propagate (W:=Smoothing.atPoint (markCoordinate (b.sites i)) ∘ b.layers)
    (Q:=D₀ i) (n:=21) (on_sextic r i) (fun i => 2*i-1) h (on_layers r k)
    (by intro i;have := BiranII.rev_total i;omega)

theorem prescribed_jets (o : b.sites 0 = (0,0)) (l : b.aux 0 = 0)
    (r : b.total h = prescription D₀) (k : Row (ordersOf fast)) :
    Smoothing.tests fast (actualSites b h) (sectionAt b h) k =
      (D₀ k.1 * C h ^ 11).coeff (slot k.2) := by
  have t := exact_residuals o l r k.1 _ (show (slot k.2).degree < ordersOf fast k.1 by
    rw [slot_degree];exact k.2.1.isLt)
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero] at t
  exact t

end
end EPI.Incidence.Coble.Transverse
