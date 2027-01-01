import EPIPaperICommonAdjointLocalKernel094
import EPIPaperICommonAdjointDeterminantKernel094

/-! II 10.2 and 10.4. Pass from the stalks to an actual line factor. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData TopologicalSpace
open EPI.ExtRow
open MonoidalClosed EPI.Incidence.PlaneMotion
open EPI.Incidence.NormalDirections.Tangent

section
/-! Paper II, Lemmas 10.2 and 10.4. From rank-one stalks of a finitely presented sheaf to a line bundle. -/
variable (M : X.Modules) [M.IsFinitePresentation]

theorem projective_on_affines
    (h : ∀ x : X, Module.Projective (X.presheaf.stalk x) (M.presheaf.stalk x))
    (U : X.Opens) (u : IsAffineOpen U) :
    Module.Projective Γ(X,U) Γ(M,U) := by
  have fp := M.finitePresentation_sections_of_isAffineOpen U u
  let x (P : Ideal Γ(X,U)) [P.IsMaximal] : U := u.isoSpec.inv ⟨P,inferInstance⟩
  have hx (P : Ideal Γ(X,U)) [P.IsMaximal] : (u.primeIdealOf (x P)).asIdeal = P :=
    congrArg PrimeSpectrum.asIdeal (Scheme.inv_hom_apply u.isoSpec ⟨P,inferInstance⟩)
  have loc : ∀ (P : Ideal Γ(X,U)) [P.IsMaximal],
      IsLocalization.AtPrime (X.presheaf.stalk (x P)) P := fun P _ => by
    simpa only [hx P] using u.isLocalization_stalk (x P)
  have lg : ∀ (P : Ideal Γ(X,U)) [P.IsMaximal],
      IsLocalizedModule.AtPrime P (M.germₗ (x P)) := fun P _ => by
    simpa only [hx P] using M.isLocalizedModule_germₗ (x P) u
  exact @Module.projective_of_localization_maximal' Γ(X,U) Γ(M,U) _ _ _
    (fun P _ => X.presheaf.stalk (x P)) _ _ loc (fun P _ => M.presheaf.stalk (x P)) _ _ _ _
    (fun P _ => M.germₗ (x P)) lg (fun P _ => h (x P)) fp

theorem line_of_stalk (h : ∀ x : X,
    Nonempty (M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
  have pr (x : X) : Module.Projective (X.presheaf.stalk x) (M.presheaf.stalk x) := by
    have : Module.Free (X.presheaf.stalk x) (M.presheaf.stalk x) :=
      Module.Free.of_equiv (h x).some.symm
    infer_instance
  have m : isFiniteLocallyFree X M :=
    M.isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U u =>
      ⟨M.finite_sections_of_isAffineOpen U u,projective_on_affines M pr U u⟩
  let E : FiniteLocallyFreeSheaf X := ⟨M,m⟩
  refine E.isInvertible_iff_forall_rank_eq_one.mpr fun x => ?_
  rw [← E.finrank_stalk x]
  exact (h x).some.finrank_eq.trans (Module.finrank_self _)
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Factor the pairing through the actual invertible kernel. -/
variable [IsIntegral X] [IsLocallyNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (U C S T : InvertibleSheaf X) (P : ExtRow U.obj C.obj) (F : ExtRow S.obj T.obj)

theorem kernel_line (D : InvertibleSheaf X) (f : F.E ⟶ D.obj) (t : F.i ≫ f ≠ 0) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (kernel f) := by
  have : F.E.IsFinitePresentation := (row_bundle F (line_bundle S) (line_bundle T)).2
  have := isFinitePresentation_kernel f
  have := line_monomorphism S D _ t
  exact line_of_stalk _ (kernel_stalk S T D F f)

theorem line_factor (a : P.E ⟶ F.E) (n : (P.i ≫ a) ≫ F.p ≠ 0)
    (D : InvertibleSheaf X) (r : F.E ⟶ D.obj) (h : a ≫ r = 0) (t : F.i ≫ r ≠ 0) :
    ∃ (L : InvertibleSheaf X) (f : P.E ⟶ L.obj) (g : L.obj ⟶ F.E),
      P.i ≫ f ≠ 0 ∧ g ≫ F.p ≠ 0 := by
  let L : InvertibleSheaf X := ⟨kernel r,kernel_line S T F D r t⟩
  let f := kernel.lift r a h
  let g := kernel.ι r
  have e : f ≫ g = a := kernel.lift_ι r a h
  rw [← e,Category.assoc,Category.assoc] at n
  refine ⟨L,f,g,fun z => n ?_,fun z => n ?_⟩
  · rw [← Category.assoc,z,zero_comp]
  · rw [z,comp_zero,comp_zero]
end

end
end EPI.Incidence.Adjoint
