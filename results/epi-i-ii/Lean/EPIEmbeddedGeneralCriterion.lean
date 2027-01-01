import EPIRestrictionKernel

/-! The conormal splits exactly when the section obstruction comes
from H¹ of the central structure sheaf. No H² vanishing, rigidity,
or rank assumption is needed for this criterion. -/
namespace EPI.ActualNormalConnecting.LineExtension
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Z : Scheme.{u}} {A U : X.Modules} {ε : Γ(X, ⊤)}
  (T : Thickening ε U) (g : Z ⟶ X) [IsClosedImmersion g] (D : ExtRow A A)
  (b : U ⟶ A) (L : InvertibleSheaf Z) (r : (pullback g).obj A ≅ L.obj.dual)
  (hD : globalSectionsSmul D.E ε = D.p ≫ D.i) (hg : g.appTop ε = 0)
  (q : A ⟶ nativePushPullLine g.ker.subschemeι D.E)
  (hq : D.p ≫ q = nativePushPullLineUnit g.ker.subschemeι D.E)
  (w : b ≫ q = 0) (h : (ShortComplex.mk b q w).ShortExact)

include hD hg hq h in
theorem effect_kernel (n : ℕ) (x : Cohomology A n) :
    cohomologyMap r.hom n (g.cohomologyPullback A n x) = 0 ↔
      ∃ u : Cohomology U n, cohomologyMap b n u = x := by
  have hp : IsIso ((pullback g).map D.p) :=
    iso_base D (scalar ε) hD (pullback g) (scalar_zero ε g hg)
  exact restriction_kernel g D.p (asIso ((pullback g).map D.p) ≪≫ r) r.hom rfl b q hq w h n x

include hD hg hq h in
theorem split_modulo (hE : HasNativeCofinalFrames D.E) :
    ∃ (i : unitLine Z ⟶ conormalAlong g.ker g) (p : conormalAlong g.ker g ⟶ L.obj)
      (z : i ≫ p = 0) (k : (ShortComplex.mk i p z).ShortExact),
      reduced D (T.p ≫ b) g L r.hom = value L ⟨_,i,p,z,k⟩ ∧
      ((∃ a : L.obj ⟶ conormalAlong g.ker g, a ≫ p = 𝟙 L.obj) ↔
        ∃ u : Cohomology U 1, cohomologyMap b 1 u =
          cohomologyδ D.short 0 1 rfl (element (T.p ≫ b))) := by
  obtain ⟨_,i,p,z,k,_,_,e⟩ := first_order_conormal T g D b L r hD hg hE q hq w h
  let R : Rows L := ⟨_,i,p,z,k⟩
  refine ⟨i,p,z,k,e,(zero_iff L R).symm.trans ?_⟩
  exact (congrArg (· = 0) e.symm).to_iff.trans
    (effect_kernel g D b L r hD hg q hq w h 1 _)

end
end EPI.ActualNormalConnecting.LineExtension
