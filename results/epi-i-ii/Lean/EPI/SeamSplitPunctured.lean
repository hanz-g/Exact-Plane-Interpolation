import EPI.SeamSplitReduced

/-! The radial map is submersive off the exceptional direction and carries singularities down to the plane. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

variable {D' : Expansion K 11} {E' : Expansion K 1} {z' ν' : Fin 2 → K} {x' y' a b : K}

variable {N : Frame K} {j : Fin 11}

open MvPolynomial

open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ValuedArc Image FastCurve
variable {w : Fin 2 → PowerSeries K} {p : K × K} {i : Fin 2} {m n : ℕ} {g : Plane K}

open SeamAffine
variable {bad : (Fin 2 → K) → Prop} {F G : Bin K}

theorem singular_multiple (s : Singular z F) (g : Bin K) : Singular z (g*F) := by
  refine ⟨by rw [map_mul,s.1,mul_zero],fun j => ?_⟩
  rw [pderiv_mul,map_add,map_mul,map_mul,s.1,s.2,mul_zero,mul_zero,add_zero]

theorem singular_down (u : z 0 ≠ 0) (h : Singular z (blow p i F)) :
    Singular (source p i z) F := by
  refine ⟨(polar_value p i z F).symm.trans h.1,fun j => ?_⟩
  obtain ⟨v,r⟩ := push_onto i u (Pi.single j 1)
  have b := PlaneBlowup.chain p i z v F
  rw [r,diff_at_basis] at b
  rw [← b]
  change (∑ j, v j * eval z (pderiv j (blow p i F))) = 0
  exact sum_eq_zero fun j _ => by rw [h.2 j,mul_zero]

theorem nonsingular_ray (r : PowerSeries.constantCoeff ∘ w = markCoordinate p)
    (t : RadialPair D' D E' E w i n m g)
    (k : ¬ Singular (source p i z) (residualBase D')) (h : z 0 ≠ 0) :
    ¬ Singular z (residualBase D) := by
  intro a
  apply k
  apply singular_down h
  rw [radial_center r t.fast]
  exact singular_multiple a _
end
end EPI.Incidence.Coble.SplitSections
