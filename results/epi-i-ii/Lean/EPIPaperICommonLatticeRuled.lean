import EPIPaperICommonLatticeConormal

/-! Rank on a pointed realized curve. Neither a Picard group identification nor a stable extension is needed. -/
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

theorem genus_value {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [IsIntegral Y]
    [IsProper (Y ↘ Spec (.of K))] (h : HasGenus (Y ↘ Spec (.of K)) g)
    {s : Copies.SpecOf K ⟶ Y} (b : s ≫ Y ↘ Spec (.of K) = 𝟙 _) :
    eulerCharBelow K Y (𝟙_ Y.Modules) 2 = 1 - (g:ℤ) := by
  obtain ⟨f,x⟩ := h
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial Y).obj 1) := f
  have z := TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus K (X:=Y) (s:=s) b
  rw [← eulerCharBelow_congr K (InvertibleSheaf.trivialObjIsoUnit Y) 2]
  exact z.trans (congrArg (fun a : ℕ => 1 - (a:ℤ)) x)

include i in
theorem ruled (C : Realized K (strict v A)) [IsIntegral C.ideal.subscheme]
    [SmoothOfRelativeDimension 1 (C.ideal.subscheme ↘ Spec (.of K))]
    (p : Nonnegative A) (r : HasGenus (C.ideal.subscheme ↘ Spec (.of K)) g)
    {s : Copies.SpecOf K ⟶ C.ideal.subscheme} (b : s ≫ C.ideal.subscheme ↘ Spec (.of K) = 𝟙 _)
    (R : C.rows) (L : InvertibleSheaf C.ideal.subscheme) (n : ℕ) :
    (n+1:ℤ)*(n*(-Coble.norm A)+2*(L.eulerDegree K + (1 - (g:ℤ)))) ≤
      2*(Module.finrank K Γ(symPow R.E n ⊗ L.obj,⊤):ℤ) := by
  have := Disk.curve_proper C
  have t := euler_rank (M:=conormalBundle C.cartier) R.short (genus_value r b) L n
  rw [conormal i C p] at t
  exact t

end
end EPI.Incidence.Coble.TwoWeights.Lattice
