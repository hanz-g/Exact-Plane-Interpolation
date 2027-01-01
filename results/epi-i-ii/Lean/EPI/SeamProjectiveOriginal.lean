import EPI.SeamProjectiveIdeals

/-! The original homogeneous principal ideals are exactly the eleven-linear-factor ideal and the distinguished pole ideal. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

variable {U : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {V W : Matrix2 A} {S' T' : Bin A} {α β k l u w : A} {σ : K →+* A}

theorem universal (S : Bin A) :
    atPair (X 0) (X 1) (MvPolynomial.map C S) = S := by
  have q : (atPair (X 0) (X 1)).comp (MvPolynomial.map C) = RingHom.id (Bin A) := by
    ext i
    · simp
    fin_cases i <;> simp
  exact DFunLike.congr_fun q S

theorem fast_poly (p : SplitSections.Separates U r S T) (g : S.IsHomogeneous 11) :
    C U.det^11*S = C (atPole U S) * ∏ i, row U (r i) := by
  have t := fast_eval (p.map (C (σ:=Fin 2))) (g.map _) (X 0) (X 1)
  rw [Matrix2.map_det,universal,← pole_map] at t
  exact t

theorem slow_poly (p : SplitSections.Separates U r S T) (g : T.IsHomogeneous 1) :
    C U.det*T = C (atZero U T) * first U := by
  have t := slow_eval (p.map (C (σ:=Fin 2))) (g.map _) (X 0) (X 1)
  rw [Matrix2.map_det,universal,← zero_map] at t
  exact t

theorem binary_ideals (p : SplitSections.Separates U r S T) (g : S.IsHomogeneous 11)
    (h : T.IsHomogeneous 1) :
    Ideal.span {S} = Ideal.span {∏ i, row U (r i)} ∧ Ideal.span {T} = Ideal.span {first U} := by
  have d := p.frame.map (C (σ:=Fin 2))
  constructor
  · rw [← Ideal.span_singleton_mul_left_unit (d.pow 11) S,fast_poly p g,
      Ideal.span_singleton_mul_left_unit (p.pole_unit.map _)]
  rw [← Ideal.span_singleton_mul_left_unit d T,slow_poly p h,
    Ideal.span_singleton_mul_left_unit (p.zero_unit.map _)]
end
end EPI.Incidence.Coble.ProjectiveRows
