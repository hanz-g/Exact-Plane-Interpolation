import EPI.SeamNewtonDeterminant

/-! Universal matrix of plane polynomials obtained from the actual reduced layers before specializing the point. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

def chart (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (x y : K) : Matrix2 (Bin K) :=
  Formula (MvPolynomial.C ∘ parameters (point e)) (residualRows D)
    (MvPolynomial.C x) (MvPolynomial.C y) (residualRows E 0) (residualRows E 1)

theorem chart_eval (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (x y : K) (z : Fin 2 → K) :
    (chart e D E x y).map (MvPolynomial.eval z) =
      Formula (parameters (point e)) (MvPolynomial.eval z ∘ residualRows D) x y
        (MvPolynomial.eval z (residualRows E 0)) (MvPolynomial.eval z (residualRows E 1)) := by
  rw [chart,formula_map,MvPolynomial.eval_C,MvPolynomial.eval_C]
  congr 1
  funext i
  simp only [Function.comp_apply,MvPolynomial.eval_C]

theorem fast (k : Framed e D E z ν M) :
    ReadsFast e (MvPolynomial.eval z ∘ residualRows D) M :=
  k.fast

theorem slow (k : Framed e D E z ν M) (u v : K) :
    MvPolynomial.eval z (residualRows E 0)*u + MvPolynomial.eval z (residualRows E 1)*v = 0 ↔
      M.left u v = 0 := by
  rw [← k.slow,hit]
  exact (congrArg (· = 0) (SlowContacts.degree_one u v E z).symm).to_iff
end
end EPI.Incidence.Coble.NewtonFrame
