import EPIPaperISexticOriginalCobleDVRSecondEiWeightedLocalSymbolSection

/-! The actual weighted local Hom coefficient restricts from any open
containing its actual native chart, when the two actual frame
isomorphisms are the prescribed direct restrictions. This is stronger
than the particular original canonical finite Q.s contact case, with
no choice of an additional normalization or additional hypothesis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev BS (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_weighted_local_Hom_coefficient_restrict_of_frames
    (i : Fin 10) (d q t : ℕ)
    (m : AS K v t ⟶ BS K v d q) (s : C K v i d q t)
    (V : (Y K v).Opens) (h : s.chart.A.val ≤ V)
    (a : O V.toScheme ≅ (AS K v t).restrict V.ι)
    (b : O V.toScheme ≅ (BS K v d q).restrict V.ι)
    (ha : s.sourceFrame = nativeDirectSubopenFrame h (AS K v t) a)
    (hb : s.targetFrame = nativeDirectSubopenFrame h (BS K v d q) b) :
    originalCobleActualEiWeightedLocalCoefficient K v i d q t m s =
      (Y K v).presheaf.map (homOfLE h).op (ambientNativeHomFrameCoefficient m V a b) :=
  (congrArg₂ (fun (a' : O s.chart.A.val.toScheme ≅ (AS K v t).restrict s.chart.A.val.ι)
    (b' : O s.chart.A.val.toScheme ≅ (BS K v d q).restrict s.chart.A.val.ι) =>
      ambientNativeHomFrameCoefficient m s.chart.A.val a' b') ha hb).trans
    (actual_native_ambient_Hom_coefficient_restrict m h a b)

end EPIPaperISexticProj.E0AlgebraicSpecialization
