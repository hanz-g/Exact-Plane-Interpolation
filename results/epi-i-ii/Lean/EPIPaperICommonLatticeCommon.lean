import EPIPaperICommonLatticeRuled

/-! Apply the rank bound at the shared rational crossing, for every extension in either direction. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra
open BinaryFrame
attribute [local instance] overClosed
variable {C : Realized K (strict v A)}
open CurveEuler (HasGenus O)
open EPI.NativeSymmetricLineSheaf
attribute [local instance] BinaryFrame.row_coherent
variable {g n : ℕ}
variable [IsIntegral C.ideal.subscheme] [SmoothOfRelativeDimension 1 (C.ideal.subscheme ↘ Spec (.of K))]
    {G : Realized K (strict v B)}

omit [IsIntegral C.ideal.subscheme] [SmoothOfRelativeDimension 1 (C.ideal.subscheme ↘ Spec (.of K))] in
theorem pointed (u : Lift.MeetsAway C G) :
    ∃ t : Copies.SpecOf K ⟶ C.ideal.subscheme, t ≫ C.ideal.subscheme ↘ Spec (.of K) = 𝟙 _ := by
  obtain ⟨_,t,_,_,z,x⟩ := u
  refine CurveEuler.common_point x ?_
  change t ≫ down (coordinates v) ≫ ProjectiveMarks.base K = _
  rw [← Category.assoc,z,ProjectiveMarks.to_base]

theorem whole_rank (u : Lift.MeetsAway C G) (p : Nonnegative A)
    (r : HasGenus (C.ideal.subscheme ↘ Spec (.of K)) g)
    (R : C.rows) (D : Div) (n : ℕ) :
    (n+1:ℤ)*(n*(-Coble.norm A)+2*(pair D A + (1 - (g:ℤ)))) ≤
      2*(Module.finrank K Γ(symPow R.E n ⊗ (onCurve C (whole i D)).obj,⊤):ℤ) := by
  obtain ⟨_,e⟩ := pointed u
  rw [← degree_whole i C p D]
  exact ruled i C p r e R _ n

theorem marked_rank (u : Lift.MeetsAway C G) (p : Nonnegative A)
    (r : HasGenus (C.ideal.subscheme ↘ Spec (.of K)) g)
    (R : C.rows) (q : Nonnegative D) (n : ℕ) :
    (n+1:ℤ)*(n*(-Coble.norm A)+2*(pair D A + (1 - (g:ℤ)))) ≤
      2*(Module.finrank K Γ(symPow R.E n ⊗ (onCurve C (markedLine (separate i) D)).obj,⊤):ℤ) := by
  obtain ⟨_,e⟩ := pointed u
  rw [← degree_marked i C p q]
  exact ruled i C p r e R _ n

end
end EPI.Incidence.Coble.TwoWeights.Lattice
