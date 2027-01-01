import EPI.RosterUnits

/-! The twenty-factor polynomial and its derivative, before and after
specialization. The sample product is reconciled with its original list. -/
namespace EPI.Roster
open Polynomial EPI.Sextic.Sample
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

variable {S T : Type*} [CommRing S] [CommRing T]

def product (x : Contact → S) : S[X] := ∏ e, (X - C (x e))
def den (x : Contact → S) (e : Contact) := (product x).eval (-x e)
def slope (x : Contact → S) (e : Contact) := 2*x e*(derivative (product x)).eval (x e)

theorem map_product (φ : S →+* T) (x : Contact → S) :
    (product x).map φ = product (φ ∘ x) := by
  simp [product,Polynomial.map_prod]

theorem map_den (φ : S →+* T) (x : Contact → S) (e : Contact) :
    φ (den x e) = den (φ ∘ x) e := by
  rw [den,← eval_map_apply,map_product,map_neg]
  rfl

theorem map_slope (φ : S →+* T) (x : Contact → S) (e : Contact) :
    φ (slope x e) = slope (φ ∘ x) e := by
  rw [slope,map_mul,map_mul,map_ofNat,← eval_map_apply,← derivative_map,map_product]
  rfl

theorem reduced_inj : Function.Injective (reduce ∘ point) := by
  intro e f h
  apply opposite_inj
  unfold opposite
  rw [← reduce_point,← reduce_point]
  exact congrArg Neg.neg h

theorem original_contacts : Finset.univ.image (reduce ∘ point) = contacts.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    rw [List.mem_toFinset,Function.comp_apply,reduce_point]
    exact mem_contacts _ _ _
  rw [Finset.card_image_of_injective _ reduced_inj,Finset.card_univ,
      List.toFinset_card_of_nodup Sextic.Sample.roster.2.2,Sextic.Sample.roster.2.1]
  simp [Contact]

theorem reduced_product : product (reduce ∘ point) = P := by
  rw [P,Multiset.map_coe,Multiset.prod_coe,← List.prod_toFinset _ Sextic.Sample.roster.2.2,
    ← original_contacts,Finset.prod_image reduced_inj.injOn]
  rfl

theorem den_nz (e : Contact) : reduce (den point e) ≠ 0 := by
  rw [map_den,den,reduced_product,Function.comp_apply,reduce_point,value_eq]
  exact (numbers _ _ _).1

theorem slope_nz (e : Contact) : reduce (slope point e) ≠ 0 := by
  rw [map_slope,slope,reduced_product]
  refine mul_ne_zero (mul_ne_zero (by decide +kernel) (point_nonzero _)) ?_
  rw [Function.comp_apply,reduce_point,derivative_eq (mem_contacts _ _ _)]
  exact (numbers _ _ _).2.1

variable {K : Type*} [Field K]

def scale (x : Contact → K) (e : Contact) : K := (den x e / slope x e)^2
def scaleO (e : Contact) := (den point e * invO (slope point e))^2

theorem map_scaleO (φ : O →+* K) (e : Contact) :
    φ (scaleO e) = scale (φ ∘ point) e := by
  rw [scaleO,scale,map_pow,map_mul,map_invO φ (slope_nz e),map_slope,map_den,div_eq_mul_inv]

theorem reduced_scale (e : Contact) :
    scale (reduce ∘ point) e = c (atBranch e.1 e.2.1 e.2.2) := by
  rw [scale,den,slope,reduced_product,Function.comp_apply,reduce_point]
  rfl

end
end EPI.Roster
