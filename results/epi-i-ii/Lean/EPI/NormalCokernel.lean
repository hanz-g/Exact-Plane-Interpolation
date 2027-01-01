import EPI.NormalDetection

/-! A finite jet presentation of the obstruction space for prescriptions on the ten points. The same quotient serves for both the sextic and the decic. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

open EPIShared.ActualAtSitesMatrix
variable {u : LocalData K}

abbrev Values (K : Type*) [Field K] (a : Div) := Row (ordersOf a) → K
abbrev matrix (v : Ten → K × K) (a : Div) := Torsion.jetMatrix v (ordersOf a) (a.1.toNat+1)
abbrev Coker (v : Ten → K × K) (a : Div) :=
  Values K a ⧸ (LinearMap.range (matrix v a).mulVecLin)

def localJets (v : Ten → K × K) (a : Div) : LocalData K →ₗ[K] Values K a where
  toFun u i := jetMap v a (u i.1) i
  map_add' f g := by funext i;simp
  map_smul' c f := by funext i;simp

def obstruction (v : Ten → K × K) (a : Div) : LocalData K →ₗ[K] Coker v a :=
  (LinearMap.range (matrix v a).mulVecLin).mkQ.comp (localJets v a)

theorem jets_at_iff : jetMap v a f = localJets v a u ↔
    ∀ i, f - u i ∈ markedIdeal (v i) ^ ordersOf a i := by
  constructor
  · intro h i
    rw [marked_iff]
    intro c d l
    let r := EPI.PolynomialJet.index c d
    have z : r.degree < ordersOf a i := by unfold r;rwa [index_degree]
    obtain ⟨j,y⟩ := every_index r
    have t := congrFun h ⟨i,⟨r.degree,z⟩,j⟩
    change (shift (v i) f).coeff (EPI.PolynomialJet.index j.val j.rev.val) =
      (shift (v i) (u i)).coeff (EPI.PolynomialJet.index j.val j.rev.val) at t
    rw [y] at t
    rw [map_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero]
    exact t
  · intro h
    funext i
    have t := low (h i.1) (EPI.PolynomialJet.index i.2.2.val i.2.2.rev.val)
      (by rw [index_degree,BiranII.rev_total];exact i.2.1.isLt)
    rw [map_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero] at t
    exact t

theorem obstruct_iff : obstruction v a u = 0 ↔ Fill v a u := by
  rw [obstruction,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    matrix,in_image_iff,Fill]
  apply exists_congr
  intro P
  rw [mem_restrictTotalDegree,← jets_at_iff]
  rfl

theorem coker_rank (v : Ten → K × K) (a : Div) (d : 0 ≤ a.1) :
    finrank K (Coker v a) + BiranII.tri (a.1.toNat+1) =
      BiranII.jetLength (ordersOf a) + h0 v a := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range (matrix v a).mulVecLin)
  have k : finrank K (LinearMap.range (matrix v a).mulVecLin) = (matrix v a).rank := by
    rw [range_mulVecLin,finrank_span_range_col]
  rw [k,finrank_pi,card_row] at h
  rw [h0_eq d,sections,system_dimension]
  have j := rank_add_planeDim (ordersOf a) v (a.1.toNat+1)
  change finrank K (Coker v a) + (matrix v a).rank = BiranII.jetLength (ordersOf a) at h
  change (matrix v a).rank + BiranII.planeDim (ordersOf a) v (a.1.toNat+1) = _ at j
  omega

end
end EPI.Incidence.Coble.Normal
