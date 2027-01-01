import EPI.SmoothCorrections
import EPI.SmoothOntoOld
import EPI.SmoothSize

/-! Full rank of the 9766-row Jacobian at every aligned center obtained from the marked frame. This uses the exact cokernel calculation, not a large determinant. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {z : Input → K} {dx : Motion K}

variable {j' : R L} {v' : Ten → L × L} {u' : Fin 2 → L} {w' : Levels → R L}
variable {dy : Levels → R K}


variable {dj : R K} {dw dg : Levels → R K} {a : Div}


variable [CharZero K] [IsAlgClosed K]


theorem vertical_onto (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F))) (b : Seed (point e) w r)
    (k : Center (point e) (affine F) u w g) (y : Outputs K) :
    ∃ z, horizontal (base (point e) (affine F) u w g) z = 0 ∧
      vertical (base (point e) (affine F) u w g) z = y := by
  let := Deform.geometric_charZero K
  obtain ⟨v',j',u',w',dy,t,c,h⟩ := Deform.decompose (generic_inj K) e l a b k.jets y
  obtain ⟨α,A,d⟩ := moving (Deform.series_constants (generic_inj K)) k t
  obtain ⟨β,B,q⟩ := correction k c
  exact ⟨α+β,by rw [map_add,A,B,zero_add],by rw [map_add,d,q,h]⟩

theorem surjective (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F))) (b : Seed (point e) w r)
    (k : Center (point e) (affine F) u w g) :
    Function.Surjective (jacobian (base (point e) (affine F) u w g)) :=
  split_surjective _ (horizontal_onto e l k) (vertical_onto e l a b k)

theorem jacobian_ranks (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F))) (b : Seed (point e) w r)
    (k : Center (point e) (affine F) u w g) :
    let D := jacobian (base (point e) (affine F) u w g)
    finrank K (LinearMap.range D) = 9766 ∧ finrank K (LinearMap.ker D) = 1360 := by
  intro D
  have f : finrank K (LinearMap.range D) = 9766 := by
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective D from surjective e l a b k),
      finrank_top,finrank_pi,number_outputs]
  have v := D.finrank_range_add_finrank_ker
  rw [f,finrank_pi,number_inputs] at v
  exact ⟨f,by omega⟩

theorem smooth (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F))) (b : Seed (point e) w r)
    (k : Center (point e) (affine F) u w g) :
    Implicit.SmoothAt equations (encode (base (point e) (affine F) u w g)) :=
  ⟨k.initial,surjective e l a b k⟩

end
end EPI.Incidence.Coble.Smoothing
