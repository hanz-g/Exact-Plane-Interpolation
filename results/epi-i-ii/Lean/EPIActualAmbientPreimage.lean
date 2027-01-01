import EPIConormalIdealRestriction
import EPISectionIdealKernel
import EPIActualRestrictionCohomology
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

/-! Compute the inverse image on the ambient scheme, and its restriction
to the closed subscheme. The restricted ideal is the actual conormal
sheaf, even if the closed immersion is not Cartier in the ambient space. -/
namespace EPI.ActualNormalConnecting.LineExtension
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} {A U : X.Modules} (J : X.IdealSheafData)
  (D : ExtRow A A) (b : U ⟶ A)

/-- The middle term from the central section, before restriction. -/
theorem ambient (hE : HasNativeCofinalFrames D.E)
    (q : A ⟶ nativePushPullLine J.subschemeι D.E)
    (p : D.p ≫ q = nativePushPullLineUnit J.subschemeι D.E)
    (w : b ≫ q = 0) (h : (ShortComplex.mk b q w).ShortExact) :
    ∃ e : (D.along b).E ≅ siteTensor D.E J.sheaf,
      e.hom ≫ nativeIdealLineMultiplication J D.E = Limits.pullback.fst D.p b := by
  obtain ⟨v,k⟩ := actual_native_closed_ideal_line_shortExact J D.E hE
  have z : nativeIdealLineMultiplication J D.E ≫ D.p ≫ q = 0 := by rw [p,v]
  refine D.preimage_iso b q w h.fIsKernel _ z ?_
  revert z
  rw [p]
  exact fun _ => k.fIsKernel

variable {Z : Scheme.{u}} (g : Z ⟶ X) (L : InvertibleSheaf Z)

abbrev conormalAlong : Z.Modules := (pullback g).obj J.sheaf

variable
  (r : (pullback g).obj A ≅ L.obj.dual)

def tensor_conormal (M : X.Modules) (e : (pullback g).obj M ≅ L.obj.dual) :
    (pullback g).obj (siteTensor M J.sheaf) ≅ (twist L).obj (conormalAlong J g) :=
  (pullback g).mapIso
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf M J.sheaf ≪≫
        (SheafOfModules.tensorUnderlyingIso M J.sheaf).symm) ≪≫
    (Functor.Monoidal.μIso (pullback g) M J.sheaf).symm ≪≫
    BraidedCategory.braiding _ _ ≪≫
    MonoidalCategory.tensorIso (Iso.refl _) (e ≪≫ eqToIso (InvertibleSheaf.dual_obj L).symm)

def ambient_conormal (e : (D.along b).E ≅ siteTensor D.E J.sheaf)
    {ε : Γ(X, ⊤)} (hD : globalSectionsSmul D.E ε = D.p ≫ D.i)
    (hg : g.appTop ε = 0) :
    (pullback g).obj (D.along b).E ≅ (twist L).obj (conormalAlong J g) := by
  have hp : IsIso ((pullback g).map D.p) :=
    iso_base D (scalar ε) hD (pullback g) (scalar_zero ε g hg)
  exact (pullback g).mapIso e ≪≫
    tensor_conormal J g L D.E (asIso ((pullback g).map D.p) ≪≫ r)

end
end EPI.ActualNormalConnecting.LineExtension
