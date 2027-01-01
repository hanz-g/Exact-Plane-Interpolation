import EPIProjSignedHomogeneousShift

/-! Powers of the actual structural coefficient and reindexing of the
actual signed homogeneous arrow. The genuine native chart frame uses
the existing integer-degree generator and its restriction theorem. -/
noncomputable section
namespace EPI.ProjSignedHomogeneousShift
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenModuleFrame
open Proj.twistingSheaf
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {D : ℕ} (F : A) (hF : F ∈ G D)
variable {f : A} (hf : f ∈ G 1) (V : (Proj G).Opens) (hV : V ≤ Proj.basicOpen G f)

theorem signedHomogeneousChartCoeff_pow (m : ℕ) (hFm : F^m ∈ G (D*m)) :
    signedHomogeneousChartCoeff G (F^m) hFm hf V hV =
      (signedHomogeneousChartCoeff G F hF hf V hV)^m := by
  refine Subtype.ext (funext fun (x : V) => HomogeneousLocalization.val_injective _ ?_)
  let _ := x.val.isPrime
  let c := signedHomogeneousChartCoeff G F hF hf V hV
  let b : x.val.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨f^D,fun h => hV x.property (x.val.isPrime.mem_of_pow_mem D h)⟩
  let B : x.val.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨f^(D*m),fun h => hV x.property (x.val.isPrime.mem_of_pow_mem (D*m) h)⟩
  have hDen : B = b^m := Subtype.ext (pow_mul f D m)
  have hL : ((signedHomogeneousChartCoeff G (F^m) hFm hf V hV).val x).val =
      Localization.mk (F^m) B :=
    signedHomogeneousChartCoeff_value G (F^m) hFm hf V hV x
  have hC : (c.val x).val = Localization.mk F b :=
    signedHomogeneousChartCoeff_value G F hF hf V hV x
  have hR : ((c^m).val x).val = Localization.mk (F^m) (b^m) :=
    (congrArg HomogeneousLocalization.val (Proj.pow_apply G c x m)).trans
      ((HomogeneousLocalization.val_pow _ _).trans
        ((congrArg (fun z => z^m) hC).trans (Localization.mk_pow m F b)))
  exact hL.trans ((congrArg (Localization.mk (F^m)) hDen).trans hR.symm)

def signedHomogeneousShiftTo (n k : ℤ) (h : n+(D : ℤ)=k) :
    Proj.twistingSheaf G n ⟶ Proj.twistingSheaf G k :=
  signedHomogeneousShift G F hF n ≫ eqToHom (congrArg (Proj.twistingSheaf G) h)

theorem signedHomogeneousShiftTo_on_chart_frame (n k : ℤ) (h : n+(D : ℤ)=k) :
    (signedHomogeneousShiftTo G F hF n k h).app V (epiThinChartGenerator n f hf V hV) =
      signedHomogeneousChartCoeff G F hF hf V hV • epiThinChartGenerator k f hf V hV := by
  subst k
  have h' : signedHomogeneousShiftTo G F hF n (n+(D : ℤ)) rfl =
      signedHomogeneousShift G F hF n := Category.comp_id _
  rw [h']
  exact signedHomogeneousShift_on_chart_frame G F hF hf V hV n

def signedNativeChartFrame (n : ℤ) :
    (show V.toScheme.Modules from SheafOfModules.unit V.toScheme.ringCatSheaf) ≅
      (Proj.twistingSheaf G n).restrict V.ι := by
  refine frameIso (Proj.twistingSheaf G n) V (epiThinChartGenerator n f hf V hV) ?_
  intro U hUV
  rw [res_epiThinChartGenerator]
  exact (epiThinChartSectionsLinearEquiv n f hf U (hUV.trans hV)).bijective

theorem signedNativeChartFrame_hom (n : ℤ) :
    (signedNativeChartFrame G hf V hV n).hom =
      frameHom (Proj.twistingSheaf G n) V (epiThinChartGenerator n f hf V hV) := rfl

end EPI.ProjSignedHomogeneousShift
