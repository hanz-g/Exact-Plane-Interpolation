import EPI.IncidenceShuffle
import EPI.IncidenceJacobian

/-! Uniqueness in the first residue class fixes the eleven sextic coefficients under quadratic conjugation. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

def solution : Point O := Classical.choose hensel

theorem solves : value system solution = 0 := (Classical.choose_spec hensel).1
theorem residue : red ∘ solution = start := (Classical.choose_spec hensel).2.1
theorem accuracy : high ∘ solution = seed (ZMod (13^20)) :=
  (Classical.choose_spec hensel).2.2.1

theorem unique (z : Point O) (h : value system z = 0) (a : red ∘ z = start) :
    z = solution := (Classical.choose_spec hensel).2.2.2.1 z h a

theorem regular {u : Point O} (h : jac solution *ᵥ u = 0) :
    u = 0 := (Classical.choose_spec hensel).2.2.2.2 u h

theorem stable : starRingEnd O ∘ solution ∘ frob = solution := by
  apply unique _ (conjugate solves)
  calc
    _ = starRingEnd k ∘ (red ∘ solution) ∘ frob := by
      funext i
      exact change_star PadicInt.toZMod _
    _ = _ := by rw [residue,frob_start]

def coeff (i : Fin 11) : ℤ_[13] := (solution (i.castAdd 22)).re

theorem descends (i : Fin 11) : solution (i.castAdd 22) = (⟨coeff i,0⟩ : O) := by
  have a := congrFun stable (i.castAdd 22)
  rw [Function.comp_apply,Function.comp_apply,frob_left,starRingEnd_apply] at a
  refine QuadraticAlgebra.ext rfl ?_
  have b := congrArg QuadraticAlgebra.im a
  rw [QuadraticAlgebra.im_star] at b
  exact self_eq_neg.mp b.symm

theorem coeff_reduced (i : Fin 11) : PadicInt.toZMod (coeff i) = (start (i.castAdd 22)).re :=
  congrArg QuadraticAlgebra.re (congrFun residue (i.castAdd 22))

theorem coeff_twenty (i : Fin 11) :
    PadicInt.toZModPow 20 (coeff i) = (seed (ZMod (13^20)) (i.castAdd 22)).re :=
  congrArg QuadraticAlgebra.re (congrFun accuracy (i.castAdd 22))

theorem coeff_two :
    PadicInt.toZModPow 2 ∘ coeff =
      ![7,4,19,55,4,116,150,49,1,85,125] := by
  funext i
  have h := congrFun accuracy (i.castAdd 22)
  let z := (seed ℤ_[13] (i.castAdd 22)).re
  have a : PadicInt.toZModPow 20 (coeff i) = PadicInt.toZModPow 20 z :=
    congrArg QuadraticAlgebra.re (h.trans (congrFun seed_high (i.castAdd 22)).symm)
  have u := (reductions 20 _).mp ((map_sub _ _ _).trans (sub_eq_zero.mpr a))
  have v := (reductions (p:=13) 2 (coeff i-z)).mpr (dvd_trans
    (pow_dvd_pow _ (by decide : 2 ≤ 20)) u)
  rw [map_sub,sub_eq_zero] at v
  rw [Function.comp_apply,v]
  change ((change (PadicInt.toZModPow 2) ∘ seed ℤ_[13]) (i.castAdd 22)).re = _
  rw [seed_map]
  fin_cases i <;> rfl

end Marked

end
end EPI.Incidence
