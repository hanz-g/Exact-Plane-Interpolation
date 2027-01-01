import EPI.SeamParameterEquiv

/-! Specialize the graph theorem to the actual normal center and the quartic inverse coordinates. -/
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

open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.NodeLocal
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {D : Expansion K 11}
variable {Q : Quartics (point e)} {s : PatchIndex} {i k : Fin 2} {p t : H 2 K}

def slope (K : Type*) [Field K] (i : Fin 2) : H 2 K →ₐ[K] Polynomial K :=
  aeval (PlaneBlowup.ray i Polynomial.X)

theorem slope_value (i : Fin 2) (f : H 2 K) (a : K) :
    (slope K i f).eval a = eval (PlaneBlowup.ray i a) f := by
  have p : (Polynomial.aeval a).comp (slope K i) = aeval (PlaneBlowup.ray i a) := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply,slope,aeval_X,aeval_X]
    by_cases t : k = i
    · rw [t,ray_eq,ray_eq,map_one]
    simp [PlaneBlowup.ray,t]
  exact (DFunLike.congr_fun p f).trans (by rw [aeval_eq_eval])

def patch (D : Expansion K 11) (Q : Quartics (point e)) (s : PatchIndex)
    (t : H 2 K) (i : Fin 2) : Piece K where
  eqn := residualBase D
  t := t
  d := NormalBase.diagonal Q s i
  b := opposite Q s i
  den := slope K i (denominator e s)
  num k := slope K i (components e s k)

theorem patch_graph [CharZero K] [IsAlgClosed K] (l : Equation (point e) F)
    (h : residualBase D = curve e F s) (v : Avoids (avoid e s) t)
    (Q : Quartics (point e)) (i : Fin 2) : Graph (patch D Q s t i) := by
  intro z a m
  have b : ¬ avoid e s z := fun r => m (v z r)
  simp only [patch,h,slope_value]
  exact point_iff Q l b i a
end
end EPI.Incidence.Coble.ParameterOpen
