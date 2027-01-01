import EPI.SeamParameterDescent

/-! On the parameter line, first invert the common denominator and then the specified surface function. -/
namespace EPI.Incidence.Coble.ParameterOpen
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open MvPolynomial Image EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.PlaneBlowup
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {z w : Fin 2 → K} {a : K}
variable {G : Piece K} {ρ : H 2 K →ₐ[K] A} {σ : Polynomial K →ₐ[K] A}

abbrev First (G : Piece K) := Localization.Away G.den
def first (G : Piece K) : Polynomial K →ₐ[K] First G :=
  IsScalarTower.toAlgHom _ _ _
def place (G : Piece K) : H 2 K →ₐ[K] First G :=
  aeval fun i => IsLocalization.Away.invSelf G.den * first G (G.num i)
def further (G : Piece K) := place G G.t
abbrev Param (G : Piece K) := Localization.Away (further G)
def second (G : Piece K) : First G →ₐ[K] Param G := IsScalarTower.toAlgHom _ _ _
def line (G : Piece K) := (second G).comp (first G)
def push (G : Piece K) := (second G).comp (place G)
def value (G : Piece K) := line G Polynomial.X

variable (G)

theorem den_unit : IsUnit (line G G.den) :=
  (IsLocalization.Away.algebraMap_isUnit (S:=First G) G.den).map (second G)

theorem further_unit : IsUnit (push G G.t) :=
  IsLocalization.Away.algebraMap_isUnit (further G)

theorem fraction (i : Fin 2) : line G G.den * push G (X i) = line G (G.num i) := by
  have t : first G G.den * IsLocalization.Away.invSelf G.den = 1 :=
    IsLocalization.Away.mul_invSelf G.den
  rw [line,push,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,← map_mul,place,aeval_X,
    ← mul_assoc,t,one_mul]

theorem param_ext {f g : Param G →ₐ[K] A} (h : f (value G) = g (value G)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (further G))
  apply IsLocalization.algHom_ext (Submonoid.powers G.den)
  exact Polynomial.algHom_ext h
end
end EPI.Incidence.Coble.ParameterOpen
