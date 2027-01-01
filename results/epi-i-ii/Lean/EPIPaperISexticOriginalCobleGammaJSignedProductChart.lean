import EPIPaperISexticOriginalCobleGammaP20SignedInsertion
import EPIActualNativeSingleProductCommonCoefficient

/-! On an actual affine degree-one chart the native marked product
insertion and the native signed P20^m insertion have the same regular
coefficient in the same target frame. No global gluing here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjSignedHomogeneousShift EPI.ActualNativeRegularProductPullback
open EPI.ActualNativeRestrictedImage EPI.ActualNativeFrameCoefficient EPI.ActualOpenModuleFrame
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev X := Proj (grade K)
private abbrev J := originalCobleGammaBinaryOldIdeal K
private abbrev H := originalCobleGammaP20TargetTwist K
private abbrev L := originalCobleGammaP20SourceTwist K

private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

private theorem same_frame {X₀ : Scheme.{u}} {D F : X₀.Modules}
    (I : X₀.IdealSheafData) (q : D ⟶ F) (V : X₀.affineOpens) (a : Γ(X₀,V.val))
    (h : IsRegular a ∧ I.ideal V = Ideal.span (Set.singleton a))
    (b : EPI.ActualNativeFramedScalarData.NativeFramedCoefficient q V.val a) :
    let W := V.val
    let i := W.ι
    ∃ (eJ : O W.toScheme ≅ (product I F).restrict i)
      (eL : O W.toScheme ≅ D.restrict i) (eH : O W.toScheme ≅ F.restrict i),
      IsRegular (W.topIso.inv a) ∧
      eJ.hom ≫ (restrictFunctor i).map (productι I F) =
        (O W.toScheme).globalSectionsSmul (W.topIso.inv a) ≫ eH.hom ∧
      eL.hom ≫ (restrictFunctor i).map q =
        (O W.toScheme).globalSectionsSmul (W.topIso.inv a) ≫ eH.hom := by
  obtain ⟨e,hE⟩ := actual_regular_product_has_native_coefficient I F V a h.1 h.2 b.targetFrame
  exact ⟨e,b.sourceFrame,b.targetFrame,EPI.NativeSectionNaturality.regular_top V.val h.1,hE,b.coefficient⟩

theorem original_Coble_Gamma_P20_power_product_has_same_affine_frame_image (d m : ℕ)
    (V : (X K).affineOpens) (f : Poly K) (hf : f ∈ grade K 1)
    (hV : V.val ≤ Proj.basicOpen (grade K) f) :
    let c := (originalCobleGammaJDegreeOneCoeff K V.val f hf hV)^m
    let L₀ := L K d m
    let H₀ := H K d
    let W := V.val
    let i := W.ι
    ∃ (eJ : O W.toScheme ≅ (product ((J K)^m) H₀).restrict i)
      (eL : O W.toScheme ≅ L₀.restrict i) (eH : O W.toScheme ≅ H₀.restrict i),
      IsRegular (W.topIso.inv c) ∧
      eJ.hom ≫ (restrictFunctor i).map (productι ((J K)^m) H₀) =
        (O W.toScheme).globalSectionsSmul (W.topIso.inv c) ≫ eH.hom ∧
      eL.hom ≫ (restrictFunctor i).map (originalCobleGammaP20PowerInsertion K d m) =
        (O W.toScheme).globalSectionsSmul (W.topIso.inv c) ≫ eH.hom := by
  let W := V.val
  let a := (originalCobleGammaJDegreeOneCoeff K W f hf hV)^m
  let s := epiThinChartGenerator (originalCobleGammaP20InDegree d m) f hf W hV
  let t := epiThinChartGenerator (originalCobleGammaP20OutDegree d) f hf W hV
  let eL := signedNativeChartFrame (grade K) hf W hV (originalCobleGammaP20InDegree d m)
  let eH := signedNativeChartFrame (grade K) hf W hV (originalCobleGammaP20OutDegree d)
  let q := originalCobleGammaP20PowerInsertion K d m
  exact same_frame ((J K)^m) q V a
    (original_Coble_Gamma_J_power_principal_on_actual_degree_one_chart K V f hf hV m)
    (framedCoefficient_of_section_readback q W a eL eH s t
      (signedNativeChartFrame_hom (grade K) hf W hV (originalCobleGammaP20InDegree d m))
      (signedNativeChartFrame_hom (grade K) hf W hV (originalCobleGammaP20OutDegree d))
      (original_Coble_Gamma_P20_power_insertion_on_degree_one_chart K d m W f hf hV))

end EPIPaperISexticProj.E0AlgebraicSpecialization
