import EPI.SeamNewtonComparison

/-! A polynomial matrix defined without extracting roots. Its formation commutes with all changes of coefficient ring. -/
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

open EPI.Incidence.Coble.FastContacts
variable {x y l r : K} {M : Frame K} {v : Fin (11+1) → K}

structure Matrix2 (A : Type*) where
  s : A
  r : A
  q : A
  t : A

def Matrix2.det (P : Matrix2 A) := P.s*P.t - P.r*P.q
def Matrix2.left (P : Matrix2 A) (u v : A) := P.s*u + P.r*v
def Matrix2.right (P : Matrix2 A) (u v : A) := P.q*u + P.t*v

def Matrix2.map (P : Matrix2 A) (σ : A →+* B) : Matrix2 B :=
  ⟨σ P.s,σ P.r,σ P.q,σ P.t⟩

theorem Matrix2.map_det (P : Matrix2 A) (σ : A →+* B) : (P.map σ).det = σ P.det := by
  simp only [map,det,map_sub,map_mul]

def Matrix2.frame (P : Matrix2 K) (h : P.det ≠ 0) : Frame K := ⟨P.s,P.r,P.q,P.t,h⟩

def Matrix2.coords (P : Matrix2 A) (h : IsUnit P.det) : Coordinates A := ⟨P.s,P.r,P.q,P.t,h⟩

def Formula (f : Fin 11 → A) (v : Fin (11+1) → A) (x y l r : A) : Matrix2 A :=
  let P := along v x y l r
  let a := slope f P
  let b := offset f P
  let d := divisor f P
  ⟨a*l,a*r,-d*y-b*l,d*x-b*r⟩

theorem formula_map (f : Fin 11 → A) (v : Fin (11+1) → A)
    (x y l r : A) (σ : A →+* B) :
    (Formula f v x y l r).map σ =
      Formula (σ ∘ f) (σ ∘ v) (σ x) (σ y) (σ l) (σ r) := by
  simp only [Formula,Matrix2.map,divisor,slope,offset,twoNumer,threeNumer,sumNumer,
    map_sub,map_mul,map_neg,map_pow,map_ofNat,moment_map,map_sum,
    ← coeff_map,along_map,Function.comp_apply]
end
end EPI.Incidence.Coble.NewtonFrame
