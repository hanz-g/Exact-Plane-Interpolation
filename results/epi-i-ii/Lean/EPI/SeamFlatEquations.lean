import EPI.SeamFlatAmbient

/-! The two affine Rees faces and the dehomogenized strict equations have the same distinguished endpoint coefficient. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

inductive Face where
  | old
  | bridge

def exponent (i : Face) (r : Fin (m+1)) : ℕ :=
  match i with
  | .old => r.val
  | .bridge => r.rev.val

theorem exponent_injective (i : Face) :
    Function.Injective (exponent (m:=m) i) := by
  intro x y e
  cases i
  · exact Fin.ext e
  simp only [exponent,Fin.val_rev] at e
  exact Fin.ext (by omega)

def chartForm (i : Face) (D : Fin (m+1) → A) :=
  ∑ r, C (D r) * X ^ (exponent i r)

def space (i : Face) (S : Expansion K m) : Ambient K :=
  match i with
  | .old => C S.base * X - vertical K
  | .bridge => vertical K * X - C S.base

def divisor (i : Face) (S : Expansion K m) : Ambient K := chartForm i S.layer

theorem chart_coeff (i : Face) (D : Fin (m+1) → A) (r : Fin (m+1)) :
    (chartForm i D).coeff (exponent i r) = D r := by
  rw [chartForm,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,(exponent_injective i).eq_iff]
  simp

theorem chart_map (i : Face) (D : Fin (m+1) → A) (σ : A →+* B) :
    Polynomial.map σ (chartForm i D) = chartForm i (σ ∘ D) := by
  simp only [chartForm,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,Function.comp_apply]
end
end EPI.Incidence.Coble.SeamFlat
