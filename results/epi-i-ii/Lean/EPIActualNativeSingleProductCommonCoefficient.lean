import EPIActualNativeRegularProductPullback
import EPIActualNativeFramedScalarData

/-! One genuine native ideal-times product compared over the same
ambient module using the already available framed-coefficient bundle. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeRestrictedImage EPI.ActualNativeFrameCoefficient
open EPI.ActualOpenModuleFrame EPI.ActualNativeFramedScalarData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {L M : X.Modules}

private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

/-- Fixes all native module and chart carriers before doing frame arithmetic. -/
def framedCoefficient_of_section_readback (q : L ⟶ M) (U : X.Opens) (a : Γ(X,U))
    (eL : O U.toScheme ≅ L.restrict U.ι) (eM : O U.toScheme ≅ M.restrict U.ι)
    (s : Γ(L,U)) (t : Γ(M,U)) (hL : eL.hom = frameHom L U s)
    (hM : eM.hom = frameHom M U t) (h : q.app U s = a • t) :
    NativeFramedCoefficient q U a := by
  refine ⟨eL,eM,?_⟩
  rw [hL,hM]
  exact (frameHom_comp_native_restrict_map q U s).trans
    ((congrArg (frameHom M U) h).trans (frameHom_scalar_coefficient M U t a))

abbrev HasCofinalSameRegularProductCoefficient (I : X.IdealSheafData) (q : L ⟶ M) : Prop :=
  ∀ (T : X.Opens) (x : T), ∃ (U : X.affineOpens) (_ : U.val ≤ T),
    x.val ∈ U.val ∧ ∃ a : Γ(X,U.val),
      IsRegular a ∧ I.ideal U = Ideal.span (Set.singleton a) ∧
        Nonempty (NativeFramedCoefficient q U.val a)

/-- The two genuine inclusions into the same module are identified
without a comparison of Čech transition functions. -/
theorem native_product_iso_of_cofinal_same_regular_coefficient
    (I : X.IdealSheafData) (q : L ⟶ M)
    (h : HasCofinalSameRegularProductCoefficient I q) :
    ∃ e : product I M ≅ L, e.hom ≫ q = productι I M := by
  refine native_iso_of_cofinal_framed_principal_images (productι I M) q ?_
  intro T x
  obtain ⟨U,hUT,hx,a,ha,hI,⟨b⟩⟩ := h T x
  obtain ⟨e,hE⟩ := actual_regular_product_has_native_coefficient I M U a ha hI b.targetFrame
  have hr : IsRegular (U.val.topIso.inv a) := EPI.NativeSectionNaturality.regular_top U.val ha
  exact ⟨U.val,homOfLE hUT,hx,e,b.sourceFrame,b.targetFrame,_,_,hr,hr,hE,b.coefficient,rfl⟩

end EPI.ActualNativeRegularProductPullback
