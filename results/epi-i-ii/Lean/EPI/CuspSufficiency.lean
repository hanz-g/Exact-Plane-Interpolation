import EPI.CuspDecicCorrection

/-! Construct an actual generic decic extending the old product. The normal correction has zero special coefficient, while the bounded complement is killed by the scaling of the slow sextic. -/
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

theorem extend_by_correction (u : s ∈ sections w slow)
    (i : g ∈ sections w quartic) (v : r' ∈ sections w quartic)
    (h : Coeff p f g) (l : Coeff p r r') {a b : L} (m : Coeff p j (a • s))
    (a' : Related p 0 a) (b' : Related p 0 b) {P : R K} {Q : R L} (k : Coeff p P Q)
    (q : Q ∈ ambient L decic.1.toNat)
    (t : b • jetMap w decic (s*r') + jetMap w decic Q = jetMap w decic (s*g)) :
    Extends p w j f := by
  let W := ambient L decic.1.toNat
  let R := polynomialLink p
  refine ⟨a • (s*g - (b • (s*r') + Q)),?_,?_⟩
  · apply (jet_zero (W.smul_mem _ (W.sub_mem (decic_degree u i)
      (W.add_mem (W.smul_mem _ (decic_degree u v)) q)))).mp
    rw [map_smul,map_sub,map_add,map_smul,t,sub_self,smul_zero]
  · rw [smul_sub,smul_add,smul_comm a b,← smul_mul_assoc,← smul_mul_assoc]
    have y : Coeff p (j*f - ((0:K) • (j*r) + (0:K) • P))
        (a • s * g - (b • (a • s * r') + a • Q)) :=
      R.sub (R.mul m h) (R.add (R.smul b' (R.mul m l)) (R.smul a' k))
    simpa only [zero_smul,add_zero,sub_zero] using y

variable [CharZero K] [IsAlgClosed K]

theorem Coupled.sufficient (t : MarkedPair p (site (point e)) w)
    (z : Coupled p (point e) w s ℓ) (h : Actual (site (point e)) J j)
    (i : f ∈ sections (site (point e)) quartic) (b : diff (point e) f = 0) :
    Extends p w j f := by
  obtain ⟨n,x,d,o⟩ := frame_decic e
  choose y m c using fun i => lift_ambient p (d.bound i)
  obtain ⟨r,k,q⟩ := missing e
  obtain ⟨g,g',a⟩ := t.sectionLift (quartic_full e) i
  obtain ⟨u,u',v⟩ := t.sectionLift (quartic_full e) k
  obtain ⟨β,P,Q,w',s',l',t'⟩ := correction t z d o c m b q a g' v u'
  obtain ⟨_,_,j',b'⟩ := z.integral t h
  exact extend_by_correction z.member g' u' a v b' j' w' s' l' t'

theorem Coupled.extends_iff (t : MarkedPair p (site (point e)) w)
    (z : Coupled p (point e) w s ℓ) (h : Actual (site (point e)) J j)
    (i : f ∈ sections (site (point e)) quartic) :
    Extends p w j f ↔ diff (point e) f = 0 :=
  ⟨z.necessary t h i,z.sufficient t h i⟩

end
end EPI.Incidence.Coble.Cusp
