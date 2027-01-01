import EPI.SeamSplitBinary

/-! Change a homogeneous binary form to the coordinates of a polynomial frame using its adjugate. -/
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

def inverse (P : Matrix2 A) : Bin A →+* Bin A :=
  plug (C P.t*X 0-C P.r*X 1) (C (-P.q)*X 0+C P.s*X 1)

theorem inverse_value (P : Matrix2 A) (F : Bin A) (x y : A) :
    atPair x y (inverse P F) = atPair (P.t*x-P.r*y) (-P.q*x+P.s*y) F := by
  simp [inverse,pair_plug]

theorem inverse_degree (P : Matrix2 A) {F : Bin A} (q : F.IsHomogeneous n) :
    (inverse P F).IsHomogeneous n := by
  simpa only [inverse,one_mul] using plug_hom q
    (((isHomogeneous_X A 0).C_mul P.t).sub ((isHomogeneous_X A 1).C_mul P.r))
    (((isHomogeneous_X A 0).C_mul (-P.q)).add ((isHomogeneous_X A 1).C_mul P.s))

theorem inverse_map (P : Matrix2 A) (F : Bin A) (σ : A →+* B) :
    MvPolynomial.map σ (inverse P F) = inverse (P.map σ) (MvPolynomial.map σ F) := by
  have u : (MvPolynomial.map σ).comp (inverse P) =
      (inverse (P.map σ)).comp (MvPolynomial.map σ) := by
    ext i
    · simp [inverse,plug]
    · fin_cases i <;> simp [inverse,plug,Matrix2.map]
  exact DFunLike.congr_fun u F

theorem inverse_nodes (P : Matrix2 A) (f : A) :
    P.left (P.t-P.r*f) (-P.q+P.s*f) = P.det ∧
    P.right (P.t-P.r*f) (-P.q+P.s*f) = f*P.det := by
  simp only [Matrix2.left,Matrix2.right,Matrix2.det]
  exact ⟨by ring,by ring⟩
end
end EPI.Incidence.Coble.SplitSections
