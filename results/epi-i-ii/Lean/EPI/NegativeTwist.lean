import EPI.BranchProduct
import EPI.RosterShift

/-! For height zero the exponent u is -x. When x is positive, (13.3)
has a numerator in addition to the four exceptional tests in §13.6.
This module computes the two remaining full-column-rank matrices
using P evaluated in the shifted coordinate. -/
namespace EPI.Roster
open EPI.Sextic EPI.Sextic.Sample Matrix Polynomial Module
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

def plus {S : Type*} [CommRing S] (a : Contact → S) (e : Contact) := a e + 1

theorem den_plus {S : Type*} [CommRing S] (a : Contact → S) (e : Contact) :
    den (plus a) e = (product a).eval (-a e - 2) := by
  rw [den,product,product,eval_prod,eval_prod]
  apply Finset.prod_congr rfl
  intro b _
  simp only [eval_sub,eval_X,eval_C,plus]
  ring

theorem map_den_plus {K : Type*} [Field K] (φ : O →+* K) (e : Contact) :
    φ (den (plus point) e) = den (plus (φ ∘ point)) e := by
  rw [map_den]
  congr 1
  funext b
  simp [plus]

def weighted (r w n : ℕ) : Matrix (Fin 10) (Fin n) F :=
  .of fun i j =>
    let a := (Sample.pairs i).1
    let b := (Sample.pairs i).2
    value (-a-2)^r * ((a+1)^(2*j.val) / a^(2*w)) -
    value (-b-2)^r * ((b+1)^(2*j.val) / b^(2*w))

theorem weighted_zero (w n : ℕ) : weighted 0 w n = shift w n := by
  ext i j
  simp only [weighted,shift,of_apply,pow_zero,one_mul]

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
private def inv43 : Matrix (Fin 3) (Fin 3) F :=
  .of ![![361,840,602],![406,976,353],![702,348,312]]

private def inv49 : Matrix (Fin 6) (Fin 6) F :=
  .of ![![866,419,127,832,965,658],![30,953,75,273,656,27],
    ![607,632,576,562,495,115],![364,807,461,31,620,873],
    ![502,511,89,401,268,906],![507,490,635,796,351,981]]

theorem weighted43 : (weighted 1 4 3).rank = 3 :=
  full _ (lower _ inv43 (by decide) (by decide) (by decide +kernel))

theorem weighted49 : (weighted 1 5 6).rank = 6 :=
  full _ (lower _ inv49 (by decide) (by decide) (by decide +kernel))

def twistedO (r w n : ℕ) : Matrix Pair (Fin n) O :=
  .of fun t j =>
    let f (e : Contact) := den (plus point) e ^ r *
      ((point e+1)^(2*j.val) * invO (point e)^(2*w))
    f (t.1,t.2,false) - f (t.1,t.2,true)

variable {K : Type*} [Field K]

def twisted (a : Contact → K) (r w n : ℕ) : Matrix Pair (Fin n) K :=
  .of fun t j =>
    let f (e : Contact) := den (plus a) e ^ r *
      ((a e+1)^(2*j.val) / a e^(2*w))
    f (t.1,t.2,false) - f (t.1,t.2,true)

theorem map_twistedO (φ : O →+* K) (r w n : ℕ) :
    (twistedO r w n).map φ = twisted (φ ∘ point) r w n := by
  ext t j
  simp only [twistedO,map_apply,of_apply,twisted,map_sub,map_pow,map_add,map_one,map_mul,
    map_den_plus,map_invO φ (point_nonzero _),div_eq_mul_inv,inv_pow,Function.comp_apply]

theorem reduced_twistedO (r w n : ℕ) :
    weighted r w n = ((twistedO r w n).map reduce).submatrix unpair id := by
  rw [map_twistedO]
  ext i j
  simp only [weighted,of_apply,original_order,submatrix_apply,twisted,den_plus,
    reduced_product,value_eq,Function.comp_apply,id_eq]

theorem twisted_rank (φ : O →+* K) (inj : Function.Injective φ) (r w n : ℕ) :
    (weighted r w n).rank ≤ (twisted (φ ∘ point) r w n).rank := by
  rw [reduced_twistedO,← map_twistedO]
  exact (rank_submatrix_le ..).trans (specialized_rank _ _ _ inj)

def atHeightZero (a : Contact → K) (d m : ℤ) :=
  twisted a (x d m).toNat (remainder d m).toNat (p d m+1).toNat

theorem weighted_eq_short_rank {d m : ℤ} (a : Strip d m) (hh : h d m = 0) :
    (weighted (x d m).toNat (remainder d m).toNat (p d m+1).toNat).rank =
    (short d m).rank := by
  by_cases e : x d m = 0
  · simp only [e,Int.toNat_zero,weighted_zero,short]
  rcases a.h_zero hh with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals try exact (e rfl).elim
  · exact weighted43.trans rank43.symm
  · exact weighted49.trans rank49.symm

theorem height_zero_twisted (φ : O →+* K) (inj : Function.Injective φ)
    {d m : ℤ} (a : Strip d m) (hh : h d m = 0) :
    finrank K (LinearMap.ker (atHeightZero (φ ∘ point) d m).mulVecLin) ≤ (χ d m).toNat := by
  have r := twisted_rank φ inj (x d m).toNat (remainder d m).toNat (p d m+1).toNat
  rw [weighted_eq_short_rank a hh] at r
  have s := (atHeightZero (φ ∘ point) d m).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi,Fintype.card_fin] at s
  rw [← (zero_height a hh).2.2,dim_short]
  unfold atHeightZero at *
  omega

end
end EPI.Roster
