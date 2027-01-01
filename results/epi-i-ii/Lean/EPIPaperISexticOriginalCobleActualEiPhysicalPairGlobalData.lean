import EPIPaperISexticOriginalCobleActualEiPhysicalExtendingCalibrationData
import EPIPaperISexticOriginalCobleDVRSecondEiTopWeightAllChartSymbols

/-! Choose the source/target extending calibration and the complete
actual weighted symbol family ONCE on the original E_i. This record
does not depend on either chosen branch or its affine refinement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

namespace Stage18PairNative
abbrev v := originalCobleDVRActualEulerCechArc K
abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
abbrev FC (i : Fin 10) (d t : ℕ) :=
  OriginalCobleActualEiWeightedFramedChart K (v K) i d (d/6) t
abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
abbrev V (i : Fin 10) (d t : ℕ) (r : FC K i d t) : (E K i).Opens :=
  f K i ⁻¹ᵁ r.chart.A.val
abbrev HS (i : Fin 10) (d t k : ℕ) :=
  nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K (v K) i t)
    (originalCobleExtendingWeightedNativeTargetOnEi K (v K) i d (d/6) t k)
end Stage18PairNative
open Stage18PairNative

structure OriginalCobleEiPhysicalPairGlobalData (i : Fin 10) (d t : ℕ)
    (m : AS K t ⟶ BS K d) where
  extending : OriginalCobleEiPhysicalExtendingCalibrationData K i d t
  coeff : ∀ r : FC K i d t, ℕ → Γ(Y K,r.chart.A.val)
  lift_mem : ∀ r, originalCobleActualEiWeightedLocalCoefficient K (v K) i d (d/6) t m r -
      homogeneousWeightLift r.chart.radius r.chart.oldEquation t (coeff r) ∈
      weightIdeal r.chart.radius r.chart.oldEquation (t+1)
  symbol : ∀ k : Fin (t/2+1), Γ(HS K i d t k.val,⊤)
  symbol_readback : ∀ k : Fin (t/2+1), ∀ r : FC K i d t,
      (HS K i d t k.val).presheaf.map (V K i d t r).leTop.op (symbol k) =
      originalCobleActualEiWeightedLocalSymbolSection K (v K) i d (d/6) t t k.val r (coeff r)

theorem exists_original_coble_actual_Ei_physical_pair_global_data
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d) :
    Nonempty (OriginalCobleEiPhysicalPairGlobalData K i d t m) := by
  classical
  obtain ⟨e⟩ := exists_original_coble_Ei_physical_extending_calibration_data K i d t
  have hd : d=d%6+6*(d/6) := (Nat.mod_add_div d 6).symm
  obtain ⟨c,hc,hs⟩ := original_coble_actual_top_weight_symbols_on_all_charts K (v K)
    i d (d/6) (d%6) t hd m
  choose s hS using hs
  exact ⟨⟨e,c,hc,s,hS⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
