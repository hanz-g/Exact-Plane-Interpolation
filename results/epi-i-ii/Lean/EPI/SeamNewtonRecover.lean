import EPI.SeamNewtonNumerators

/-! If the roots are affine images of a fixed configuration, the slope and translation have a common polynomial denominator. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open Polynomial Bridge
variable {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {f : ι → A} {g : ι → K}
variable {p : Polynomial K} {a b c d : K} {e : FieldOfDefinition →+* K}
variable {m n : ℕ}

variable {h : Fin 11 → K} {F : Polynomial A}

def divisor (f : Fin 11 → A) (P : Polynomial A) :=
  11 * P.coeff 11 * twoNumer P * moment f 3

def slope (f : Fin 11 → A) (P : Polynomial A) :=
  11 * threeNumer P * moment f 2

def offset (f : Fin 11 → A) (P : Polynomial A) :=
  sumNumer P * twoNumer P * moment f 3 - threeNumer P * moment f 2 * (∑ i, f i)

structure Recovers (f : Fin 11 → K) (P : Polynomial K) (a b : K) : Prop where
  regular : divisor f P ≠ 0
  linear : slope f P = divisor f P * a
  constant : offset f P = divisor f P * b

theorem recover [CharZero K] (h₂ : moment h 2 ≠ 0) (h₃ : moment h 3 ≠ 0)
    (l : a ≠ 0) (k : c ≠ 0) (b : K) :
    Recovers h (C c * nodes (fun i => a*h i+b) univ) a b := by
  constructor
  · rw [divisor,lead_nodes,two_nodes,moment_affine]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) k)
      (mul_ne_zero (pow_ne_zero _ k) (mul_ne_zero (pow_ne_zero _ l) h₂))) h₃
  · rw [slope,divisor,three_nodes,lead_nodes,two_nodes,moment_affine,moment_affine]
    ring
  rw [offset,divisor,three_nodes,lead_nodes,two_nodes,moment_affine,moment_affine,sum_nodes,
    sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
end
end EPI.Incidence.Coble.NewtonFrame
