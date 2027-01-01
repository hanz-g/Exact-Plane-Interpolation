import EPI.SeamSplitInverse

/-! Eleven prescribed zeros determine a binary form of degree eleven up to its pole value. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

theorem sufficient [Infinite K] (h : Function.Injective f)
    (q : ∀ i, atPair (P.t-P.r*f i) (-P.q+P.s*f i) (Seam.polynomial v) = 0) :
    ∃ r : K, inverse P (Seam.polynomial v) = C r * binary f := by
  let g := NewtonFrame.along v P.t (-P.q) P.s P.r
  have d : g.natDegree ≤ Fintype.card (Fin 11) := by
    rw [Fintype.card_fin]
    exact along_degree _ _ _ _ _
  obtain ⟨r,w⟩ := factor h d (fun i => by dsimp only [g];rw [along_eval];exact q i)
  refine ⟨r,affine_test (inverse_degree _ (poly_hom _)) ((binary_degree f).C_mul r) ?_⟩
  intro z
  have y := congrArg (Polynomial.eval z) w
  dsimp only [g] at y
  rw [inverse_value,mul_one,mul_one,map_mul,pair_const,binary_value]
  simpa only [along_eval,Polynomial.eval_mul,Polynomial.eval_C,nodes,Polynomial.eval_prod,
    Polynomial.eval_sub,Polynomial.eval_X,productAt,mul_one] using y
end
end EPI.Incidence.Coble.SplitSections
