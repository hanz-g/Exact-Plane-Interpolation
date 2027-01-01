import EPI.SeamAffineRadial

/-! Off the exceptional line the differential is onto. A common residual divisor therefore forces a nontransverse intersection back on the plane. -/
namespace EPI.Incidence.Coble.SeamAffine
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.SeamFlat
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open MvPolynomial Image
variable {z w : Fin 2 → K} {F G P Q D : Bin K} {S T : Expansion K m}
variable {α : Type*} [Fintype α] {u : α → Fin 2 → K}

variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {p : K × K} {i : Fin 2} {j : Patch}

variable {W : Fin 2 → PowerSeries K} {β : Plane K}

theorem remove_multiple (c : eval z P ≠ 0) (b : eval z G = 0)
    (k : FastSmooth.Tangent z F (P*G)) : FastSmooth.Tangent z F G := by
  intro a r
  have y := k a r
  simp only [pderiv_mul,map_add,map_mul,b,mul_zero,zero_add] at y
  apply mul_left_cancel₀ c
  linear_combination y

theorem tangent_down (l : z 0 ≠ 0) (t : FastSmooth.Tangent z (blow p i F) (blow p i G)) :
    FastSmooth.Tangent (source p i z) F G := by
  intro a b
  obtain ⟨v,r⟩ := push_onto i l (Pi.single a 1)
  obtain ⟨u,k⟩ := push_onto i l (Pi.single b 1)
  have f := MarkedMeet.minor t v u
  rw [PlaneBlowup.chain,PlaneBlowup.chain,PlaneBlowup.chain,PlaneBlowup.chain,r,k,
    diff_at_basis,diff_at_basis,diff_at_basis,diff_at_basis] at f
  exact f

theorem forces_tangent (t : eval z D = 0) (g : D ∣ blow p i F)
    (l : z 0 ≠ 0) (n : eval z P ≠ 0) (d : D ∣ P * blow p i G) :
    eval (source p i z) F = 0 ∧ eval (source p i z) G = 0 ∧
    FastSmooth.Tangent (source p i z) F G := by
  have f : eval z (blow p i F) = 0 := by
    obtain ⟨r,k⟩ := g
    rw [k,map_mul,t,zero_mul]
  have a : eval z (P*blow p i G) = 0 := by
    obtain ⟨r,k⟩ := d
    rw [k,map_mul,t,zero_mul]
  rw [map_mul] at a
  have b := (mul_eq_zero.mp a).resolve_left n
  have q := tangent_down l (remove_multiple n b (common_tangent t g d))
  rw [polar_value] at f b
  exact ⟨f,b,q⟩
end
end EPI.Incidence.Coble.SeamAffine
