import EPIActualClosedBoundarySheafifiedProductLift
import EPIPaperISexticOriginalCobleOldNamedLineBundleMinusGamma

/-! The actual old-line boundary of the Coble specialization. The
original named H⁰ theorem eliminates the genuine seam kernel inside
the same old morphism model. The central-family comparison with W is
separate and is not assumed or asserted here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualClosedBoundary
open EPI.SchemeActualIdealTimesModule
open EPIPaperISexticProj
open scoped AlgebraicGeometry

namespace EPI.ActualClosedBoundary
universe u

/-- Take true top sections of the native O-module Hom, then identify
with the original ambient module morphisms on this same scheme. -/
def nativeLinearHomTopEquiv {Y : Scheme.{u}} (A B : Y.Modules) :
    Γ(nativeLinearHomModuleSheaf A B,⊤) ≃ (A ⟶ B) :=
  (nativeLinearHomModuleSectionsEquiv A B ⊤).trans
    ((siteLinearHomNativeOpenEquiv A B ⊤).symm.trans
      ((siteSectionsEquivTop (A.val.linearHom B).obj).symm.trans
        (SheafOfModules.linearHomSectionsEquiv A B)))

end EPI.ActualClosedBoundary

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev I := originalCobleStrictTransformIdeal K
private abbrev A (t : ℕ) : (Y K).Modules := ((originalCobleOldExceptionalIdeal K)^t).sheaf
private abbrev L (d : ℤ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) d)
private abbrev T (d : ℤ) : (Y K).Modules :=
  TauCeti.SheafOfModules.tensorProduct (Y K).sheaf (I K).sheaf (L K d)
private abbrev P (d : ℤ) : (Y K).Modules := (idealTimesModule (I K) (L K d)).toSheafOfModules

/-- Original dense and marked opens use the actual pulled plane twist
frames, and the same frames restrict to smaller actual opens. -/
theorem originalCobleOld_pulledTwist_hasCofinalFrames (d : ℤ) :
    HasNativeCofinalFrames (L K d) := by
  intro U x hx
  obtain ⟨i,hV,⟨e⟩⟩ := originalCobleOld_pulled_plane_twist_locally_trivial K d x
  let V := (originalCobleGluedOldProjection K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K i)
  refine ⟨V ⊓ U,inf_le_right,⟨hV,hx⟩,?_⟩
  exact ⟨restrictNativeFrame _ (homOfLE inf_le_left) e⟩

private def originalCobleOld_kernelSectionsEquiv (d : ℤ) (t : ℕ) :
    Γ(originalCobleOld_lineBundleMinusStrictTransform K d t,⊤) ≃ (A K t ⟶ P K d) := by
  let e := originalCobleOld_lineBundleMinusStrictTransformIso K d t
  let f := Scheme.Modules.Hom.app (X := Y K) e.hom ⊤
  let _ : IsIso f :=
    (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := e.hom)).1 (Iso.isIso_hom e) ⊤
  exact (Equiv.ofBijective f (ConcreteCategory.bijective_of_isIso f)).trans
    ((nativeLinearHomTopEquiv (A K t) (T K d)).trans
      ((Iso.refl (A K t)).homCongr (originalCobleOld_strictTransform_named_site_tensor_iso K d)))

/-- The fixed original strict transform detects the same old native
maps, by the actual ideal-product lift and the already proved original
named (H^0) vanishing. -/
theorem originalCobleOld_gamma_pullback_hom_eq_zero (d : ℕ) (hd : d < 6) (t : ℕ)
    (a : A K t ⟶ L K (d : ℤ)) (ha : (pullback (I K).subschemeι).map a = 0) :
    a = 0 := by
  obtain ⟨b,hb⟩ := exists_factor_actual_product_of_pullback_zero (I K)
    (originalCobleOld_pulledTwist_hasCofinalFrames K (d : ℤ)) a ha
  let e := originalCobleOld_kernelSectionsEquiv K (d : ℤ) t
  let b₀ : A K t ⟶ P K (d : ℤ) := b
  have hb₀ : b₀ ≫ inclusion (I K) (L K (d : ℤ)) = a := hb
  have hz : b₀ = (0 : A K t ⟶ P K (d : ℤ)) := e.symm.injective
    ((originalCobleOld_lineBundleMinusStrictTransform_H0_eq_zero K d hd t (e.symm b₀)).trans
      (originalCobleOld_lineBundleMinusStrictTransform_H0_eq_zero K d hd t (e.symm 0)).symm)
  exact hb₀.symm.trans
    ((congrArg (fun g : A K t ⟶ P K (d : ℤ) => g ≫ inclusion (I K) (L K (d : ℤ))) hz).trans
      (CategoryTheory.Limits.zero_comp (f := inclusion (I K) (L K (d : ℤ)))))

/-- Genuine old-side seam pullback is injective on the actual native
Hom representing original old-line sections. -/
theorem originalCobleOld_gamma_pullback_hom_injective (d : ℕ) (hd : d < 6) (t : ℕ) :
    Function.Injective
      (fun a : A K t ⟶ L K (d : ℤ) => (pullback (I K).subschemeι).map a) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply originalCobleOld_gamma_pullback_hom_eq_zero K d hd t
  have hab' : (pullback (I K).subschemeι).map a = (pullback (I K).subschemeι).map b := hab
  rw [Functor.map_sub, hab', sub_self]

end EPIPaperISexticProj.E0AlgebraicSpecialization
