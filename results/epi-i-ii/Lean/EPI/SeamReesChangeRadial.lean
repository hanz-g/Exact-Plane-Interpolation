import EPI.SeamReesChangeBlow

/-! The strict-transform identity holds already over the power-series ring. The leading sextic comparison leaves one parameter multiple. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {i : Fin 2} {p : K × K} {z : Fin 2 → K}
variable {w : Fin 2 → PowerSeries K} {p' : Geometric K × Geometric K}
variable {S T : Expansion K m} {q : Bin (Geometric K)} {f : Bin K}

def whole (S : Expansion K m) := NodeLocal.assembled S.base S.layer
def genericOf (S : Expansion K m) := MvPolynomial.map (genericMap K) (whole S)

theorem actual_factor (r : ArcPoint w p p') (k : genericOf S = q)
    (l : genericOf T = strict p' i n q) (t : q ∈ markedIdeal p' ^ n) :
    radial w i (whole S) = X 0 ^ n * whole T := by
  apply MvPolynomial.map_injective (genericMap K) (generic_inj K)
  rw [radial_field _ r.2,map_mul,map_pow,map_X]
  change blow p' i (genericOf S) = X 0 ^ n * genericOf T
  rw [k,l,strict_factor i t]

theorem central_factor (r : ArcPoint w p p') (k : residualBase S = f)
    (l : residualBase T = strict p i 2 f) (t : f ∈ markedIdeal p ^ 2) :
    ∃! b, radial w i S.base = X 0 ^ 2 * T.base + b * C PowerSeries.X := by
  apply extract
  rw [radial_field _ r.1,map_pow,map_X]
  change blow p i (residualBase S) = X 0 ^ 2 * residualBase T
  rw [k,l,strict_factor i t]

theorem central_ne (d : regular T z) : residualBase T ≠ 0 := by
  intro k
  have a := d.base
  rw [k] at a
  exact a ⟨map_zero _,fun _ => by simp⟩

end
end EPI.Incidence.Coble.ReesChange
