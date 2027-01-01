import EPIPaperISexticOriginalCobleDVRSecondEiActualWeightedOrderInduction

/-! The actual weighted order is valid in every framed local
chart of the same E_i. Adjoin a given chart to its genuine
cofinal cover; do not change the section or the marking. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t
private abbrev W (i : Fin 10) (d q t : ℕ) (s : C K v i d q t) : (E K i).Opens := originalCobleActualEiToSecond K v i ⁻¹ᵁ s.chart.A.val
private abbrev H (i : Fin 10) (d q t l k : ℕ) :=
  nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
    (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k)
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf


theorem original_coble_actual_extending_weighted_order_at_least_t_on_every_Ei_chart
    (i : Fin 10) (d q varpi t : ℕ) (hd : d = varpi+6*q)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf)
    (m : A K v t ⟶ B K v d q) (r : C K v i d q t) :
    originalCobleActualEiWeightedLocalCoefficient K v i d q t m r ∈
      weightIdeal r.chart.radius r.chart.oldEquation t := by
  obtain ⟨R,hR⟩ := exists_original_coble_Ei_weighted_framed_open_cover K v i d q t
  let R' : Option (E K i) → C K v i d q t :=
    fun x => match x with
      | none => r
      | some j => R j
  have hC : (⨆ j, W K v i d q t (R' j)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (hR.ge (Opens.mem_top x))
    exact Opens.mem_iSup.mpr ⟨some j,hj⟩
  exact original_coble_actual_extending_weighted_order_at_least_t_on_Ei
    K v i d q varpi t hd eZ m R' hC none
end EPIPaperISexticProj.E0AlgebraicSpecialization
