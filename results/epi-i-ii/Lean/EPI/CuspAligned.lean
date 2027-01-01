import EPI.CuspRead
import EPI.CuspSlowProduct

/-! A matched decic forces the limiting tangent class. First correct the quartic by a term reducing to zero, then divide the two-column relation by the nonzero first coordinate. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {x : ι → R K} {y : ι → R L}

open EPI.Leading
variable {j ℓ : R K} {r' : R L}

variable [CharZero K]

theorem aligned (t : MarkedPair p (site (point e)) w)
    (u : Probe (point e) f) (b : s ∈ sections w slow)
    (j : top 1 (shift (w 0) s) ≠ 0)
    (h : g ∈ sections w quartic) (m : Coeff p f g)
    (k : r' ∈ sections w decic)
    (d : Detached (site (point e)) decic x) (a : ∀ i, Coeff p (x i) (y i))
    {c : ι → L} (z : s*g - r' = ∑ i, c i • y i) :
    ∃ (μ : L) (ℓ : R K), μ ≠ 0 ∧ Coupled p (point e) w (μ • s) ℓ := by
  obtain ⟨α,β,l⟩ := linear_split (homogeneousComponent_isHomogeneous 1 (shift (w 0) s))
  have r : α ≠ 0 ∨ β ≠ 0 := by
    by_contra! q
    exact j (by rw [l,q.1,q.2,zero_smul,zero_smul,add_zero])
  obtain ⟨n,q,i,w'⟩ := (jets_entries t a decic).normalize_line d.injective
    (u.outside d) (line_compatible t m 1) (line_compatible t m 0)
    r (slow_columns b h k z l)
  refine ⟨α⁻¹,coord K 0 + q • coord K 1,inv_ne_zero n,
    (sections w slow).smul_mem _ b,?_,u.balanced d (by rw [map_add,map_smul];exact w')⟩
  rw [map_smul,map_smul,l,smul_add,inv_smul_smul₀ n,smul_smul]
  exact normal_line i

variable [IsAlgClosed K]

theorem via_decic (t : MarkedPair p (site (point e)) w)
    (u : Probe (point e) f) (h : Actual (site (point e)) J j)
    (a : Coeff p j s) (b : s ∈ sections w slow) (i : top 1 (shift (w 0) s) ≠ 0)
    (l : Coeff p (j*f) r') (k : r' ∈ sections w decic) :
    ∃ (μ : L) (ℓ : R K), μ ≠ 0 ∧ Coupled p (point e) w (μ • s) ℓ := by
  obtain ⟨n,x,d,z⟩ := complement (site (point e)) decic
  choose y g c using fun i => lift_ambient p (d.bound i)
  have r := decic_three e
  rw [h0_eq (by decide)] at r
  rw [r,ambient_rank] at z
  have q : finrank K (sections (site (point e)) quartic) +
      Fintype.card (Fin n) = BiranII.tri 11 := by rw [quartic_three,Fintype.card_fin];exact z
  obtain ⟨G,H,M,C,Z⟩ := detach_split d c g q t h a b u.1 l k
  exact aligned t u b i H M k d c Z

end
end EPI.Incidence.Coble.Cusp
