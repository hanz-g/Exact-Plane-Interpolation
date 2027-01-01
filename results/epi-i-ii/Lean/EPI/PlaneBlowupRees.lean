import EPI.PlaneBlowupTransform

/-! Radial generator and slope inside the actual homogeneous localization of the marked Rees algebra. Pulling back a plane equation recovers its native coefficient. -/
namespace EPI.Incidence.Coble.PlaneBlowup
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {i a : Fin 2} {m : ℕ} {P₀ : Bin A} {b : A}
open EPIOneMarkedRees.Overlap.Fractions HomogeneousLocalization

def radial (p : K × K) (i : Fin 2) := nativeCoeff p i (markedGenerator p i)
def slope (p : K × K) (i : Fin 2) : NativeChart p i :=
  Away.mk (actualGrading p) (degreeOne_mem p i) 1 (degreeOne p i.rev)
    (by simpa using degreeOne_mem p i.rev)

theorem native_injective (p : K × K) (i : Fin 2) : Function.Injective (nativeCoeff p i) := by
  intro f g h
  apply IsFractionRing.injective (R K) (BaseFrac K)
  change baseCoeff K f = baseCoeff K g
  rw [← chartFrac_nativeCoeff p i f,h,chartFrac_nativeCoeff]

theorem generator_ne (p : K × K) (i : Fin 2) : markedGenerator p i ≠ 0 := by
  intro a
  have t := axis_image p i
  rw [a,map_zero] at t
  exact X_ne_zero _ t.symm

theorem ratio (p : K × K) (i : Fin 2) :
    radial p i * slope p i = nativeCoeff p i (markedGenerator p i.rev) := by
  apply chartFrac_injective
  rw [map_mul,mul_comm,radial,chartFrac_nativeCoeff,chartFrac_nativeCoeff]
  have y := chartFrac_mk_cleared p i 1 (degreeOne p i.rev)
    (by simpa using degreeOne_mem p i.rev)
  have z := evalAtOne_homogeneous p 1 (degreeOne p i.rev) (degreeOne_mem p _)
  rw [pow_one,← z,evalAtOne_degreeOne] at y
  exact y

theorem cancel (p : K × K) (i : Fin 2) (m : ℕ) {x y : NativeChart p i}
    (h : radial p i ^ m * x = radial p i ^ m * y) : x = y := by
  have n : chartFrac p i (radial p i) ≠ 0 := by
    rw [radial,chartFrac_nativeCoeff]
    exact (map_ne_zero_iff (baseCoeff K) (IsFractionRing.injective ..)).mpr (generator_ne p i)
  apply chartFrac_injective
  have k := congrArg (chartFrac p i) h
  rw [map_mul,map_mul] at k
  have y₀ : chartFrac p i (radial p i ^ m) = (chartFrac p i (radial p i)) ^ m := map_pow (chartFrac p i) _ _
  rw [y₀] at k
  exact mul_left_cancel₀ (pow_ne_zero m n) k

def native (p : K × K) (i : Fin 2) : R K →+* NativeChart p i :=
  eval₂Hom ((nativeCoeff p i).comp C) ![radial p i,slope p i]

theorem native_C (p : K × K) (i : Fin 2) (x : K) :
    native p i (C x) = nativeCoeff p i (C x) := eval₂Hom_C ..

theorem native_r (p : K × K) (i : Fin 2) :
    native p i (X 0) = radial p i := eval₂Hom_X' ..

theorem native_t (p : K × K) (i : Fin 2) :
    native p i (X 1) = slope p i := eval₂Hom_X' ..

theorem native_pull (p : K × K) (i : Fin 2) (q : R K) :
    native p i (blow p i q) = nativeCoeff p i q := by
  have v (j : Fin 2) :
      native p i (blow p i (markedGenerator p j)) = nativeCoeff p i (markedGenerator p j) := by
    by_cases a : j = i
    · subst j
      rw [axis_image,native_r]
      rfl
    have b : j = i.rev := by fin_cases i <;>fin_cases j <;> first | rfl | exact False.elim (a rfl)
    rw [b,other_image,map_mul,native_r,native_t,ratio]
  induction q using MvPolynomial.induction_on with
  | C c => rw [blow_C,native_C]
  | add f g h l => rw [map_add,map_add,h,l,map_add]
  | mul_X f j h =>
    have e := v j
    rw [markedGenerator,map_sub,map_sub,blow_C,native_C,map_sub,sub_left_inj] at e
    rw [map_mul,map_mul,e,h,map_mul]

end
end EPI.Incidence.Coble.PlaneBlowup
