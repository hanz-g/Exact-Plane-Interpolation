import EPI.CuspArithmetic
import EPI.CuspModulus

/-! Lift the recorded two by two block to the valuation ring. Its two rows each contribute one factor of 13 and the residual determinant reduces to eight times the quadratic generator. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

theorem good_unit {x : Digit} {u : O} (h : good x = true) (t : second u = readDigit x) :
    IsUnit u := by
  have z : second u = second (entry x.1 x.2) := by
    rw [second,change_entry]
    exact t
  apply is_unit
  rw [same z,red,change_entry]
  intro e
  have a := congrArg (fun r : k => r.re.val) e
  have b := congrArg (fun r : k => r.im.val) e
  simp only [entry,ZMod.val_natCast,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,
    ZMod.val_zero] at a b
  simp [good,a,b] at h

def last (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) (Quad R) :=
  !![entry 6 11,entry 2 0;entry 7 11,entry 11 0]

theorem last_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (last R).map (change f) = last S := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> exact change_entry _ _ _

theorem last_det : (last (ZMod 13)).det = entry 0 8 := by
  rw [Matrix.det_fin_two]
  decide +kernel

theorem final_congr {D : Matrix (Fin 2) (Fin 2) Digit} (h : finalBlock D = true) :
    D.map readDigit = (13:k₂) • last (ZMod (13^2)) := by
  simp only [finalBlock,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta,Fin.reduceFinMk,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,a,b,c,d]
    <;> decide +kernel

theorem final_order {M : Matrix (Fin 2) (Fin 2) O}
    (h : M.map second = (13:k₂) • last (ZMod (13^2))) : ExactTwo M.det := by
  rw [← last_map (PadicInt.toZModPow (p:=13) 2)] at h
  choose q a b using fun i j => divide (a:=M i j) (b:=last ℤ_[13] i j) (congrFun (congrFun h i) j)
  let N := Matrix.of q
  have l : M = (13:O) • N := Matrix.ext a
  have m : N.map red = last (ZMod 13) := by
    rw [← last_map (PadicInt.toZMod (p:=13))]
    exact Matrix.ext b
  refine ⟨N.det,is_unit ?_,?_⟩
  · rw [RingHom.map_det,RingHom.mapMatrix_apply,m,last_det]
    decide +kernel
  rw [l,Matrix.det_smul,Fintype.card_fin]

end
end EPI.Incidence.Coble.Cusp
