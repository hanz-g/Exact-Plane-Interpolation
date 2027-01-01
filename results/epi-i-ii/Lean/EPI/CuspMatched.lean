import EPI.CuspAligned
import EPI.CuspSlow

/-! Part I, Lemma 4.2 from the decic realization of one generator of the normal pencil. No limiting tangent or vanishing assumption on the degree eighteen system. -/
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

/-- The old equation times the representative of X²+2Y² belongs to the
specialization of the decic system. Only this one generator is required. -/
def DecicMatch (p : Place S K L) (x : Point K) (w : Ten → L × L) :=
  ∃ j f y, Actual (site x) J j ∧ Probe x f ∧
    y ∈ sections w decic ∧ Coeff p (j*f) y

variable [CharZero K] [IsAlgClosed K]

theorem DecicMatch.tangent (t : MarkedPair p (site (point e)) w)
    (u : DecicMatch p (point e) w) (q : Actual w slow s) :
    ∃ (μ : L) (ℓ : R K), μ ≠ 0 ∧ Coupled p (point e) w (μ • s) ℓ := by
  obtain ⟨j,f,y,h,r,k,l⟩ := u
  obtain ⟨c,b,z,g,o⟩ := slow_normalize t h q
  obtain ⟨m,a,n,v⟩ := via_decic t r h z g o l k
  rw [smul_smul] at v
  exact ⟨m*c,a,mul_ne_zero n b,v⟩

theorem DecicMatch.no_partner (t : MarkedPair p (site (point e)) w)
    (u : DecicMatch p (point e) w) (q : Actual w slow s) :
    ¬ Effective w partner := by
  obtain ⟨_,_,_,v⟩ := u.tangent t q
  exact v.no_partner t

theorem DecicMatch.exclude [IsAlgClosed L] (t : MarkedPair p (site (point e)) w)
    (u : DecicMatch p (point e) w) (q : Actual w slow s)
    (j : StrictBound w) (c : Component w a) (h : projection a = n • ray) :
    Kdot a ≤ 0 := by
  obtain ⟨_,_,_,v⟩ := u.tangent t q
  exact v.exclude t j c h

def fast := systemClass 67 23 21

theorem fast_slow [IsAlgClosed L] (t : MarkedPair p (site (point e)) w)
    (u : DecicMatch p (point e) w)
    (b : Actual w fast g) (q : Actual w slow s) (f : Prime g) (r : Prime s)
    (c : Component w a) (h : projection a = n • ray) : Kdot a ≤ 0 := by
  have k : 0 < Kdot fast := by simp [k_formula,fast,systemClass,Fin.sum_univ_succ]
  have l : 0 < Kdot slow := by simp [k_formula,slow,systemClass,Fin.sum_univ_succ]
  have d : fast ≠ slow := fun z => by
    have q : (67 : ℤ) = 6 := congrArg Prod.fst z
    omega
  exact u.exclude t q (joint_strict ((sample_bound e).transfer t.dim)
    (t.inj (sites_injective e)) b q f r k l d) c h

end
end EPI.Incidence.Coble.Cusp
