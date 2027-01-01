import EPIPaperISexticOriginalCobleDVRSecondEiWeightedSymbolSectionsAgree
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedFramedCover

/-! The actual local weighted symbol and its compatibility on a
common native chart. Isolate the exact coefficient-to-frame comparison
from the global unique gluing telescope. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (d q t : ℕ) (s : C K v i d q t) : (E K i).Opens := f K v i ⁻¹ᵁ s.chart.A.val
private abbrev H (i : Fin 10) (d q t l k : ℕ) :=
  nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
    (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k)

abbrev originalCobleActualEiWeightedLocalCoefficient
    (i : Fin 10) (d q t : ℕ) (m : A K v t ⟶ B K v d q) (s : C K v i d q t) : Γ(Y K v,s.chart.A.val) :=
  ambientNativeHomFrameCoefficient m s.chart.A.val s.sourceFrame s.targetFrame

private abbrev RawChart (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev RawOpen (i : Fin 10) (r : RawChart K v i) : (E K i).Opens := f K v i ⁻¹ᵁ r.A.val
private abbrev rho (i : Fin 10) (r : RawChart K v i) :
    Γ(Y K v,r.A.val) →+* Γ(E K i,RawOpen K v i r) := originalCobleActualEiWeightedResidueRead K v i r

private abbrev nativeSymbolSection {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (a : Γ(X,U)) (b : Γ(M,U)) : Γ(M,U) := a • b

abbrev originalCobleActualEiWeightedLocalSymbolSection
    (i : Fin 10) (d q t l k : ℕ) (s : C K v i d q t) (b : ℕ → Γ(Y K v,s.chart.A.val)) :
    Γ(H K v i d q t l k,W K v i d q t s) :=
  nativeSymbolSection (H K v i d q t l k) (RawOpen K v i s.chart)
    (rho K v i s.chart (b k))
    (originalCobleActualEiWeightedNativeHomFrame K v i d q t l k s.chart s.sourceFrame s.targetFrame)

set_option maxRecDepth 4096 in
theorem original_coble_actual_Ei_weighted_local_symbols_agree
    (i : Fin 10) (d q t l k : ℕ) (hk : 2*k ≤ l) (m : A K v t ⟶ B K v d q)
    (r : RawChart K v i) (s₀ s₁ : C K v i d q t)
    (h₀ : r.A.val ≤ s₀.chart.A.val) (h₁ : r.A.val ≤ s₁.chart.A.val)
    (b₀ : ℕ → Γ(Y K v,s₀.chart.A.val)) (b₁ : ℕ → Γ(Y K v,s₁.chart.A.val))
    (hb₀ : originalCobleActualEiWeightedLocalCoefficient K v i d q t m s₀ -
      homogeneousWeightLift s₀.chart.radius s₀.chart.oldEquation l b₀ ∈
        weightIdeal s₀.chart.radius s₀.chart.oldEquation (l+1))
    (hb₁ : originalCobleActualEiWeightedLocalCoefficient K v i d q t m s₁ -
      homogeneousWeightLift s₁.chart.radius s₁.chart.oldEquation l b₁ ∈
        weightIdeal s₁.chart.radius s₁.chart.oldEquation (l+1)) :
    (H K v i d q t l k).presheaf.map
      (originalCobleActualEiWeightedChartOpenHom K v i r s₀.chart h₀ :
        RawOpen K v i r ⟶ W K v i d q t s₀).op
      (originalCobleActualEiWeightedLocalSymbolSection K v i d q t l k s₀ b₀) =
    (H K v i d q t l k).presheaf.map
      (originalCobleActualEiWeightedChartOpenHom K v i r s₁.chart h₁ :
        RawOpen K v i r ⟶ W K v i d q t s₁).op
      (originalCobleActualEiWeightedLocalSymbolSection K v i d q t l k s₁ b₁) :=
  original_coble_extending_weighted_symbol_sections_agree_on_actual_common_chart K v i d q t l k hk m
    r s₀.chart s₁.chart h₀ h₁ s₀.sourceFrame s₁.sourceFrame s₀.targetFrame s₁.targetFrame
    b₀ b₁ hb₀ hb₁

end EPIPaperISexticProj.E0AlgebraicSpecialization
