import EPIPaperISexticOriginalCobleDVRSecondEiActualTopWeightCoefficientFamily

/-! Use the genuinely exhaustive atlas of all actual framed weighted
charts on the original E_i. The two later chosen physical contact
refinements are therefore in this same atlas, and all top weight
coefficients simultaneously come from genuine global native
symbol sections. No compatibility hypothesis on the local choices. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (d q t : ℕ) (r : C K v i d q t) : (E K i).Opens :=
  f K v i ⁻¹ᵁ r.chart.A.val
private abbrev H (i : Fin 10) (d q t k : ℕ) :=
  nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
    (originalCobleExtendingWeightedNativeTargetOnEi K v i d q t k)

theorem original_coble_actual_top_weight_symbols_on_all_charts
    (i : Fin 10) (d q varpi t : ℕ) (hd : d=varpi+6*q)
    (m : A K v t ⟶ B K v d q) :
    ∃ b : ∀ r : C K v i d q t, ℕ → Γ(Y K v,r.chart.A.val),
      (∀ r, originalCobleActualEiWeightedLocalCoefficient K v i d q t m r -
        homogeneousWeightLift r.chart.radius r.chart.oldEquation t (b r) ∈
          weightIdeal r.chart.radius r.chart.oldEquation (t+1)) ∧
      ∀ k : Fin (t/2+1), ∃ s : Γ(H K v i d q t k.val,⊤), ∀ r : C K v i d q t,
        (H K v i d q t k.val).presheaf.map (W K v i d q t r).leTop.op s =
          originalCobleActualEiWeightedLocalSymbolSection K v i d q t t k.val r (b r) := by
  classical
  let R : C K v i d q t → C K v i d q t := id
  have hCover : (⨆ r, W K v i d q t (R r)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨r,_,hr⟩ := exists_original_coble_actual_Ei_weighted_framed_chart K v i d q t
      ⊤ x (Opens.mem_top _)
    exact Opens.mem_iSup.mpr ⟨r,(Scheme.Hom.mem_preimage _).mpr hr⟩
  obtain ⟨b,hb⟩ := exists_original_coble_actual_top_weight_coefficient_family K v i d q varpi t hd m R
  refine ⟨b,hb,?_⟩
  intro k
  have hk : 2*k.val ≤ t := by omega
  obtain ⟨s,hs,_⟩ := original_coble_extending_weighted_symbol_global_section K v i d q t t k.val hk m
    R hCover b hb
  exact ⟨s,hs⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
