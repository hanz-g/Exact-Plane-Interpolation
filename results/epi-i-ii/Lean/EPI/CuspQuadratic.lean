import EPI.CuspSufficiency

/-! Three projective values determine a quadratic. The endpoint equation is exactly membership in the given base point free pencil. -/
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

def third (K : Type*) [Field K] : Fin 3 → Fin 2 → K := ![![0,1],![1,0],![1,1]]

theorem three_distinct (K : Type*) [Field K] : Separate (third K) := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨1,one_ne_zero⟩
    · exact ⟨0,one_ne_zero⟩
    exact ⟨0,one_ne_zero⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [third,wedge]

theorem quadratic_hom (a b : K) : (quadratic a b).IsHomogeneous 2 := by
  have t : (axis K).IsHomogeneous 2 :=
    (isHomogeneous_X K (0:Fin 2)).mul (isHomogeneous_X K 1)
  have h : ((2 : H 2 K) * MvPolynomial.X 1^2).IsHomogeneous 2 := by
    rw [two_mul]
    exact (isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)
  exact (t.C_mul a).add (((isHomogeneous_X_pow 0 2).add h).C_mul b)

theorem pencil_iff {Q : H 2 K} (h : Q.IsHomogeneous 2) :
    eval ![0,1] Q = 2 * eval ![1,0] Q ↔ ∃ a b, Q = quadratic a b := by
  constructor
  · intro e
    let b := eval ![1,0] Q
    let a := eval ![1,1] Q - 3*b
    refine ⟨a,b,sub_eq_zero.mp ((three_distinct K).determine
      (by decide : 2+1 = Fintype.card (Fin 3)) (h.sub (quadratic_hom a b)) ?_)⟩
    intro i
    rw [map_sub,sub_eq_zero]
    fin_cases i
    · simpa [third,quadratic,axis,b,map_ofNat,mul_comm] using e
    · simp [third,quadratic,axis,b,map_ofNat]
    simp [third,quadratic,axis,a,b,map_ofNat]
    ring
  rintro ⟨a,b,rfl⟩
  simp [quadratic,axis,map_ofNat,mul_comm]

theorem diff_iff {Q : H 2 K} (i : f ∈ sections (site (point e)) quartic)
    (b : residualRelation (point e) 4 2 1 f Q) (h : Q.IsHomogeneous 2) :
    diff (point e) f = 0 ↔ ∃ a b, Q = quadratic a b := by
  rw [difference_value i b,mul_eq_zero,or_iff_right (pairs_ne e),sub_eq_zero,pencil_iff h]

theorem Coupled.pencil [CharZero K] [IsAlgClosed K] (t : MarkedPair p (site (point e)) w)
    (z : Coupled p (point e) w s ℓ) (h : Actual (site (point e)) J j)
    (i : f ∈ sections (site (point e)) quartic) {Q : H 2 K}
    (b : residualRelation (point e) 4 2 1 f Q) (a : Q.IsHomogeneous 2) :
    Extends p w j f ↔ ∃ c d, Q = quadratic c d :=
  (z.extends_iff t h i).trans (diff_iff i b a)

end
end EPI.Incidence.Coble.Cusp
