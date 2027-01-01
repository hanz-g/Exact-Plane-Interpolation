import EPIPaperICommonCoarseCoherentInternalHom
import EPIPaperICommonSpecializationCompletedNodes
import EPINativeThickIdealStalkImage
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Class

/-! I, §7.5. Evaluation at completed stalks and comparison with the ordinary tensor product on the invertible locus. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. An actual completed sheaf Hom acts on completed stalks by the expected evaluation. -/
open IsLocalRing Specialization
variable (M N) (x : X)

/-- Completed stalk with the scalar ring used in the two node charts. -/
abbrev hat (M : X.Modules) (x : X) :=
  AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (M.presheaf.stalk x)

def homStalk [M.IsFinitePresentation] :
    (homSheaf M N).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x) :=
  SheafOfModules.ihomStalkEquiv (R:=X.sheaf) M N x

def homHat [IsLocallyNoetherian X] [M.IsFinitePresentation] [N.IsFinitePresentation] :
    hat (homSheaf M N) x ≃ₗ[formalRing (X.presheaf.stalk x)]
      (hat M x →ₗ[formalRing (X.presheaf.stalk x)] hat N x) :=
  let _ := finite_stalk M x
  let _ := finite_stalk N x
  (AdicCompletion.congr _ (homStalk M N x)).trans (completeHom _)

def germHat (hx : x ∈ U) (s : Γ(M,U)) : hat M x :=
  AdicCompletion.of _ _ (M.presheaf.germ U x hx s)

def localApply (s : Γ(homSheaf M N,U)) (i : V ⟶ U) (v : Γ(M,V)) : Γ(N,V) :=
  ((SheafOfModules.ihomObjEquiv (R:=X.sheaf) M N U s).val.app (op (Over.mk i))) v

theorem homHat_germ [IsLocallyNoetherian X] [M.IsFinitePresentation] [N.IsFinitePresentation]
    (hx : x ∈ U) (s : Γ(homSheaf M N,U)) (i : V ⟶ U) (hv : x ∈ V) (v : Γ(M,V)) :
    homHat M N x (germHat _ x hx s) (germHat M x hv v) =
      germHat N x hv (localApply M N s i v) := by
  have := finite_stalk M x
  have := finite_stalk N x
  rw [homHat,LinearEquiv.trans_apply,germHat,germHat,germHat]
  change completeHom _ (AdicCompletion.map _ (homStalk M N x).toLinearMap _) _ = _
  rw [AdicCompletion.map_of,completeHom_of_apply]
  exact congrArg (AdicCompletion.of _ _) (SheafOfModules.ihomStalkComparison_germ_apply
    (R:=X.sheaf) M N x U hx s V i hv v)
end

section
/-! I, §7.5. Complete the unit and the included ideal as sheaves, retaining their actual germs. -/
open IsLocalRing Specialization EPI.NativeThickIdealStalkImage
variable (I : X.IdealSheafData) (x : X)

def ringHat : hat (𝟙_ X.Modules) x ≃ₗ[formalRing (X.presheaf.stalk x)]
    formalRing (X.presheaf.stalk x) :=
  AdicCompletion.congr _ (unitStalkLinearEquiv x).symm

theorem ringHat_germ (hx : x ∈ U) (s : Γ(X,U)) :
    ringHat x (germHat (𝟙_ X.Modules) x hx s) =
      algebraMap _ (formalRing (X.presheaf.stalk x)) (X.presheaf.germ U x hx s) := by
  let _ := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  refine (AdicCompletion.map_of (maximalIdeal (X.presheaf.stalk x)) (unitStalkLinearEquiv x).symm.toLinearMap _).trans ?_
  exact congrArg (AdicCompletion.of _ _) (unitStalkLinearEquiv_symm_germ x U hx s)

theorem ideal_injective : Function.Injective (includedIdealStalk I x) :=
  (unitStalkLinearEquiv x).symm.injective.comp (I.sheafι.stalkₗ_injective_of_mono x)

def idealStalk :
    I.sheaf.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] I.stalkIdeal x :=
  (LinearEquiv.ofInjective _ (ideal_injective I x)).trans
    (LinearEquiv.ofEq _ _ (actual_native_included_ideal_stalk_range I x))

def idealHat [IsLocallyNoetherian X] :
    hat I.sheaf x ≃ₗ[formalRing (X.presheaf.stalk x)]
      (I.stalkIdeal x).map (algebraMap (X.presheaf.stalk x) (formalRing (X.presheaf.stalk x))) :=
  (AdicCompletion.congr _ (idealStalk I x)).trans (idealEquiv _ _)

theorem idealHat_germ [IsLocallyNoetherian X] (hx : x ∈ U) (s : Γ(I.sheaf,U)) :
    (idealHat I x (germHat I.sheaf x hx s)).val =
      algebraMap _ (formalRing (X.presheaf.stalk x))
        (X.presheaf.germ U x hx (I.sheafι.app U s)) := by
  rw [idealHat,LinearEquiv.trans_apply,germHat]
  change (idealEquiv _ _ (AdicCompletion.map _ (idealStalk I x).toLinearMap _)).val = _
  rw [AdicCompletion.map_of,idealEquiv_apply]
  exact congrArg (algebraMap _ _) (actual_native_included_ideal_stalk_germ I U x hx s)
end

section
/-! I, §7.5. The sheaf operations for the two signed horizontal corrections. -/
open CategoryTheory.Limits
variable (M N)

theorem finite_ideal [IsLocallyNoetherian X] (I : X.IdealSheafData) :
    I.sheaf.IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    kernelZeroIsoSource (isFinitePresentation_kernel (0 : I.sheaf ⟶ I.sheaf))

theorem finite_unit (X : Scheme.{u}) : (𝟙_ X.Modules).IsFinitePresentation :=
  isFinitePresentation_of_isInvertible _

def dualOf : X.Modules := homSheaf M (𝟙_ X.Modules)

/-- Form the product as Hom from the dual. On a node taking the
ordinary tensor alone would not, in general, give the prescribed weight. -/
def product : X.Modules := homSheaf (dualOf M) N

theorem finite_dual [IsLocallyNoetherian X] [M.IsFinitePresentation] :
    (dualOf M).IsFinitePresentation := by
  have := finite_unit X
  exact finite_hom _ _

theorem finite_product [IsLocallyNoetherian X] [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (product M N).IsFinitePresentation := by
  have := finite_dual M
  exact finite_hom _ _

def dualPullback [M.IsFinitePresentation] (p : Y ⟶ X) [Flat p] :
    (Scheme.Modules.pullback p).obj (dualOf M) ≅ dualOf ((Scheme.Modules.pullback p).obj M) :=
  homPullback M (𝟙_ X.Modules) p ≪≫
    homIso (Iso.refl _) (Functor.Monoidal.εIso (Scheme.Modules.pullback p)).symm

def productPullback [IsLocallyNoetherian X] [M.IsFinitePresentation]
    (p : Y ⟶ X) [Flat p] :
    (Scheme.Modules.pullback p).obj (product M N) ≅
      product ((Scheme.Modules.pullback p).obj M) ((Scheme.Modules.pullback p).obj N) :=
  let _ := finite_dual M
  homPullback (dualOf M) N p ≪≫ homIso (dualPullback M p) (Iso.refl _)
end

section
/-! I, §7.5. Comparison with line bundles over the smooth locus. -/
open LineBundleClass
variable (L D : InvertibleSheaf X)

def productIso {M' N' : X.Modules} (e : M ≅ M') (f : N ≅ N') :
    product M N ≅ product M' N' :=
  homIso (homIso e (Iso.refl _)) f

def homLine : homSheaf L.obj N ≅ L.dual.obj ⊗ N :=
  (L.tensorDualIhomIso N).symm ≪≫ β_ _ _

def dualLine : dualOf L.obj ≅ L.dual.obj :=
  Iso.refl _

/-- On the line locus the product recovers the ordinary tensor class.
Only an isomorphism on this locus is needed for the generic fibre. -/
theorem productLine : Nonempty (product L.obj N ≅ L.obj ⊗ N) := by
  have t : mk L.dual.dual = mk L := by
    rw [← inv_mk, ← inv_mk, inv_inv]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp t
  exact ⟨homIso (dualLine L) (Iso.refl _) ≪≫ homLine L.dual ≪≫
    (e ⊗ᵢ Iso.refl N)⟩
end

end
end EPI.FastChain.Coarse
