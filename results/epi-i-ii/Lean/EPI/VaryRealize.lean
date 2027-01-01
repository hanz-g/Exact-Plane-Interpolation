import EPI.VaryAlign
import EPI.VaryRow

/-! Every requested obstruction vector occurs as the first derivative of the twelve plane rows along an actual family satisfying the old global jet constraints. No smoothing parameter is turned on here. -/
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


structure Change (A : Arc π) (φ : K →+* L) (x : Point K) (j : R K)
    (U : Fin 2 → K) (w g : Levels → R K) (v' : Ten → L × L)
    (j' : R L) (U' : Fin 2 → L) (w' : Levels → R L) (dy : Levels → R K) : Prop where
  marks : MarkedPair π (site x) v'
  origin : v' 0 = (0,0)
  equation : Coeff π j j'
  old : j' ∈ sections v' J
  vector : ∀ i, Related π (U i) (U' i)
  layers : ∀ i, Coeff π (w i) (w' i)
  line : w' 0 = X 0
  global : ∀ i, w' i ∈ sections v' (Seam.layer i.val 0)
  derivative : ∀ i, Expansion A (fixedRows j (direction U j) w g i) (dy i)
    (fixedRows j' (direction U' j') w' (MvPolynomial.map φ ∘ g) i)

theorem prescribed [CharZero K] [IsAlgClosed K] [CharZero L]
    {σ : PowerSeries K →+* L} (a : Function.Injective σ)
    (e : FieldOfDefinition →+* K) (z : Equation (point e) F)
    (u : Aligned (point e) (direction U (affine F))) (b : Seed (point e) w r)
    (h : Jets (affine F) (direction U (affine F)) w g) (q : Fin 11 → K) :
    ∃ v' j' U' w' dy, Change (seriesArc a) (σ.comp PowerSeries.C) (point e)
      (affine F) U w g v' j' U' w' dy ∧
      Response (point e) (direction U (affine F)) dy q := by
  obtain ⟨dx,x',s,p,rfl⟩ := free_curve a e q
  have t := p.pair
  have o := t.opens (opens e)
  obtain ⟨j',c,k⟩ := generic_sextic e t s (affine_sextic e z).1
  obtain ⟨U',v,l⟩ := align_lift e z t c k u
  obtain ⟨w',r',m⟩ := lift_stack e t s b
  have f := directional_rel c v
  obtain ⟨dy,y⟩ := rows_expansion (series_constants a) c f m.planes_rel g
  choose dr d using fun i => developed (seriesArc a) (m.traces_rel i)
  have r₀ (i) := (d i).expand
  have read := reading_fixed e (series_constants a) t o (pairs_regular o) f l b h m.hom
    m.simple m.planes (Ideal.pow_le_pow_right (by decide : 1 ≤ 2) k.order) k.zero r₀ y
  exact ⟨site x',j',U',w',dy,⟨t.sites,first_site _,c,k.member,v,m.planes_rel,m.first,
    fun i => relax (m.planes i).1,y⟩,moving_line p b m r₀ read⟩

end
end EPI.Incidence.Coble.Deform
