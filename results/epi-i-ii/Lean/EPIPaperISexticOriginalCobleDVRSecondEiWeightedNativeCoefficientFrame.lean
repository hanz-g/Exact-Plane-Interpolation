import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedChart
import EPIPaperISexticOriginalCobleDVRSecondPulledFirstExceptionalRegularAtlas
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingModules
import EPIActualNativeOpenTensorPairFrame
import EPIActualNativePulledIdealGeneratorFrameBasis
import EPIActualNativeLinearHomFrameNaturalSection

/-! The line for one true weighted symbol on the original E_i,
before any normal-line simplification. Its source and target are
literal native closed pullbacks of A, B and the two actual ideal
powers. These are the module powers, not zero image ideals. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPI.ActualIdealRegularFrame EPI.ActualRegularPrincipalClosedAffine
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i

abbrev originalCobleActualEiToSecond (i : Fin 10) : E K i ⟶ Y K v :=
  Limits.pullback.fst (originalCobleGluedOldProjection K)
    (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)) ≫
      originalCobleDVRSecondActualOldAmbientInclusion K v

private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (r : C K v i) := f K v i ⁻¹ᵁ r.A.val

abbrev originalCobleExtendingWeightedNativeSourceOnEi (i : Fin 10) (t : ℕ) : (E K i).Modules :=
  (Scheme.Modules.pullback (f K v i)).obj (A K v t)

abbrev originalCobleExtendingWeightedNativeTargetOnEi (i : Fin 10) (d q l k : ℕ) : (E K i).Modules :=
  siteTensor (siteTensor ((Scheme.Modules.pullback (f K v i)).obj (B K v d q))
      ((Scheme.Modules.pullback (f K v i)).obj ((J K v)^(l-2*k)).sheaf))
    ((Scheme.Modules.pullback (f K v i)).obj ((V K v)^k).sheaf)

def originalCobleActualEiRadiusPowerFrame (i : Fin 10) (r : C K v i) (n : ℕ) :
    O r.A.val.toScheme ≅ ((J K v)^n).sheaf.restrict r.A.val.ι :=
  generatorOpenIso ((J K v)^n) r.A (r.radius^n)
    ((affine_generator_regular_of_regular_principal_atlas (J K v)
      (original_coble_actual_second_pulled_first_exceptional_regular_principal K v)
      r.A r.radius r.radius_ideal).left.pow n)
    (show ((J K v)^n).ideal r.A = Ideal.span (Set.singleton (r.radius^n)) from
      (congrArg (fun I : Ideal Γ(Y K v,r.A.val) => I^n) r.radius_ideal).trans
        (Ideal.span_singleton_pow r.radius n))
    r.A.val le_rfl

def originalCobleActualEiOldPowerFrame (i : Fin 10) (r : C K v i) (n : ℕ) :
    O r.A.val.toScheme ≅ ((V K v)^n).sheaf.restrict r.A.val.ι :=
  generatorOpenIso ((V K v)^n) r.A (r.oldEquation^n) (r.old_regular.left.pow n)
    (show ((V K v)^n).ideal r.A = Ideal.span (Set.singleton (r.oldEquation^n)) from
      (congrArg (fun I : Ideal Γ(Y K v,r.A.val) => I^n) r.old_ideal).trans
        (Ideal.span_singleton_pow r.oldEquation n))
    r.A.val le_rfl

def originalCobleActualEiWeightedNativeSourceFrame
    (i : Fin 10) (t : ℕ) (r : C K v i)
    (a : O r.A.val.toScheme ≅ (A K v t).restrict r.A.val.ι) :
    O (W K v i r).toScheme ≅ (originalCobleExtendingWeightedNativeSourceOnEi K v i t).restrict
      (W K v i r).ι :=
  pullbackOpenFrame (f K v i) r.A.val (A K v t) a

def originalCobleActualEiWeightedNativeTargetFrame
    (i : Fin 10) (d q l k : ℕ) (r : C K v i)
    (b : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι) :
    O (W K v i r).toScheme ≅ (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k).restrict
      (W K v i r).ι := by
  let g := f K v i
  let M := (Scheme.Modules.pullback g).obj (B K v d q)
  let R := (Scheme.Modules.pullback g).obj ((J K v)^(l-2*k)).sheaf
  let N := (Scheme.Modules.pullback g).obj ((V K v)^k).sheaf
  let eb := pullbackOpenFrame g r.A.val (B K v d q) b
  let er := pullbackOpenFrame g r.A.val ((J K v)^(l-2*k)).sheaf
    (originalCobleActualEiRadiusPowerFrame K v i r (l-2*k))
  let en := pullbackOpenFrame g r.A.val ((V K v)^k).sheaf
    (originalCobleActualEiOldPowerFrame K v i r k)
  exact actualNativeOpenTensorPairFrame (siteTensor M R) N (W K v i r)
    (actualNativeOpenTensorPairFrame M R (W K v i r) eb er) en

abbrev originalCobleActualEiWeightedNativeHomFrame (i : Fin 10) (d q t l k : ℕ)
    (r : C K v i) (a : O r.A.val.toScheme ≅ (A K v t).restrict r.A.val.ι)
    (b : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι) :
    Γ(nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
      (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k),W K v i r) :=
  nativeLinearHomFrameSection _ _ (W K v i r)
    (originalCobleActualEiWeightedNativeSourceFrame K v i t r a)
    (originalCobleActualEiWeightedNativeTargetFrame K v i d q l k r b)

theorem original_coble_actual_Ei_weighted_native_Hom_frame_is_basis
    (i : Fin 10) (d q t l k : ℕ) (r : C K v i)
    (a : O r.A.val.toScheme ≅ (A K v t).restrict r.A.val.ι)
    (b : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι)
    (T : (E K i).Opens) (hT : T ≤ W K v i r) :
    Function.Bijective (fun c : Γ(E K i,T) =>
      c • (nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
        (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k)).presheaf.map (homOfLE hT).op
          (originalCobleActualEiWeightedNativeHomFrame K v i d q t l k r a b)) :=
  native_linearHom_frame_section_is_basis _ _ (W K v i r)
    (originalCobleActualEiWeightedNativeSourceFrame K v i t r a)
    (originalCobleActualEiWeightedNativeTargetFrame K v i d q l k r b) T hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
