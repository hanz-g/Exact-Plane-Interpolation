import EPICohomologyRestrictionIso
import EPIConormalRepresentatives

/-! Acyclicity of the centre is enough to read off every positive
degree by the specific restriction to the original embedded curve. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening LineExtension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [Y.Over (Spec (CommRingCat.of k))] (i : Y ⟶ X) {ε : Γ(X, ⊤)}
  (T : Thickening ε (central i)) (M : InvertibleSheaf X)
  (C : Realized k ((pullback i).obj M.obj))

def readAmbient (n : ℕ) : Cohomology (M.obj ⊗ central i) n →+ Cohomology (normal C.ideal) n :=
  (cohomologyMap (coefficientIso i T M C).hom n).comp
    ((inside i M C).cohomologyPullback (M.obj ⊗ central i) n)

variable [IsClosedImmersion i] [IsIntegral Y]

theorem readAmbient_bijective (hp : T.p = quotient i) (acy : Acyclic Y) (n : ℕ) :
    Function.Bijective (readAmbient i T M C (n+1)) := by
  let g := inside i M C
  obtain ⟨w,h⟩ := C.equation
  obtain ⟨q,hq,z,s⟩ := central_equation i C.ideal.subschemeι T hp M (sectionArrow i M C) w h
  obtain ⟨e,he⟩ := Thickening.change_source g g.ker.subschemeι (asIso g.toImage)
    (Scheme.Hom.toImage_imageι g) M.obj
  have hq' : (T.overLine M).p ≫ q ≫ e.inv = nativePushPullLineUnit g M.obj := by
    rw [← Category.assoc,hq]
    exact ((congrArg (· ≫ e.inv) he).symm.trans (by rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]))
  have vanish (d : ℕ) : Subsingleton (Cohomology (central i) (d+1)) := by
    let _ := acy d
    exact (direct_bijective i (line Y) (d+1)).injective.subsingleton
  let m := n+1
  have u : Function.Bijective (cohomologyMap q m) :=
    restriction_bijective _ s m (vanish n) (vanish (n+1))
  have v : Function.Bijective (cohomologyMap (q ≫ e.inv) m) := by
    have b : Function.Bijective (cohomologyMap e.inv m) :=
      (cohomologyAddEquivOfIso e m).symm.bijective
    exact Eq.mp (congrArg Function.Bijective (funext (Hmap_comp q e.inv m)).symm) (b.comp u)
  let a := ((pullbackComp C.ideal.subschemeι i).app M.obj).symm ≪≫ C.iso
  exact restrict_bij g (T.overLine M).p (q ≫ e.inv) hq' a
    (coefficientIso i T M C).hom (coefficientIso_hom i T M C) m v

def ambientIso (hp : T.p = quotient i) (acy : Acyclic Y) :
    Cohomology (M.obj ⊗ central i) 1 ≃+ C.group :=
  AddEquiv.ofBijective _ (readAmbient_bijective i T M C hp acy 0)

end
end EPI.ActualNormalConnecting.Realized
