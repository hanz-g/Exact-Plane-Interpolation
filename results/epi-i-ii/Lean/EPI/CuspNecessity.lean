import EPI.CuspMissing

/-! A decic specializing to j times a quartic forces its residual quadratic to satisfy the precise equation of the pencil. -/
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

variable {u : Point K} {t : MarkedPair p (site (point e)) w}

def Extends (p : Place S K L) (w : Ten → L × L) (j f : R K) :=
  ∃ y ∈ sections w decic, Coeff p (j*f) y

theorem correct_member (t : MarkedPair p (site (point e)) w)
    (z : Coupled p (point e) w s ℓ) (h : Actual (site (point e)) J j)
    (b : f ∈ sections (site (point e)) quartic)
    (q : Extends p w j f) [CharZero K] [IsAlgClosed K]
    (d : Detached (site (point e)) decic x)
    (size : Fintype.card ι + 1 = Fintype.card (Row (ordersOf decic)))
    (l : ∀ i, Coeff p (x i) (y i)) (r : ∀ i, y i ∈ ambient L decic.1.toNat) :
    ∃ g ∈ sections w quartic, Coeff p f g ∧
      lineColumn w g (top 1 (shift (w 0) s)) ∈ LinearMap.range (jets w decic y).mulVecLin := by
  obtain ⟨a,n,_,k⟩ := z.integral t h
  obtain ⟨P,m,v⟩ := q
  rw [decic_rows] at size
  have u : finrank K (sections (site (point e)) quartic) + Fintype.card ι = BiranII.tri 11 := by
    rw [quartic_three,show BiranII.tri 11 = 66 by decide];omega
  obtain ⟨g,b',c,f',y'⟩ := detach_split d l r u t h k ((sections w slow).smul_mem _ z.member) b v m
  refine ⟨g,b',c,a⁻¹ • f',?_⟩
  rw [mulVecLin_apply,mulVec_smul,jets_apply,← y',map_sub,(jet_zero (mem_ambient m)).mpr m,
    sub_zero,smul_mul_assoc,map_smul,inv_smul_smul₀ n,slow_product z.member b']

theorem Coupled.necessary [CharZero K] [IsAlgClosed K]
    (t : MarkedPair p (site (point e)) w) (z : Coupled p (point e) w s ℓ)
    (h : Actual (site (point e)) J j)
    (b : f ∈ sections (site (point e)) quartic) (q : Extends p w j f) :
    diff (point e) f = 0 := by
  obtain ⟨n,x,d,o⟩ := frame_decic e
  choose y r l using fun i => lift_ambient p (d.bound i)
  obtain ⟨g,_,c,m,k⟩ := correct_member t z h b q d o l r
  obtain ⟨a,u,_⟩ := (jets_entries t l decic).coordinates d.injective
    (line_pair t c z.tangent) m k
  exact d.annihilate z.balance z.linear ⟨a,u⟩

end
end EPI.Incidence.Coble.Cusp
