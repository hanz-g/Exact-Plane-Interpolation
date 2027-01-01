import EPIPaperISexticOriginalCobleDVRSecondEiWeightedSymbolGlobalSection
import EPIPaperISexticOriginalCobleDVRSecondEiActualWeightedNativeHomZero

/-! Original §13.3 lower-weight induction on the actual total
extending section, not on an arbitrary central restriction.
For every cover by genuine framed weighted charts of the same
E_i, all local coefficients have weight at least t. The proof
glues the actual symbol to its actual native coefficient Hom,
uses its negative-degree vanishing and advances one weight. -/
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

theorem original_coble_actual_extending_weighted_order_at_least_t_on_Ei
    (i : Fin 10) (d q varpi t : ℕ) (hd : d = varpi+6*q)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf)
    (m : A K v t ⟶ B K v d q)
    {ι : Type u} (R : ι → C K v i d q t)
    (hCover : (⨆ j, W K v i d q t (R j)) = ⊤) :
    ∀ j, originalCobleActualEiWeightedLocalCoefficient K v i d q t m (R j) ∈
      weightIdeal (R j).chart.radius (R j).chart.oldEquation t := by
  classical
  let a (j : ι) := originalCobleActualEiWeightedLocalCoefficient K v i d q t m (R j)
  have hInd : ∀ l : ℕ, l ≤ t → ∀ j, a j ∈ weightIdeal (R j).chart.radius (R j).chart.oldEquation l := by
    intro l
    induction l with
    | zero =>
      intro _ j
      have hOne : (1 : Γ(Y K v,(R j).chart.A.val)) ∈
          weightIdeal (R j).chart.radius (R j).chart.oldEquation 0 := by
        simpa only [pow_zero,mul_one] using
          weight_monomial (R j).chart.radius (R j).chart.oldEquation 0 0 0 (by omega)
      have hTop := Ideal.eq_top_of_isUnit_mem _ hOne isUnit_one
      simpa only [hTop] using (show a j ∈ (⊤ : Ideal Γ(Y K v,(R j).chart.A.val)) from by simp)
    | succ l ih =>
      intro hlt j
      have hl : l < t := hlt
      have hL := ih hl.le
      have hRep (j : ι) : ∃ b : ℕ → Γ(Y K v,(R j).chart.A.val),
          a j - homogeneousWeightLift (R j).chart.radius (R j).chart.oldEquation l b ∈
            weightIdeal (R j).chart.radius (R j).chart.oldEquation (l+1) := by
        obtain ⟨_,⟨b,hb,_⟩,_⟩ := actual_weighted_native_coefficients_exist_unique
          (R j).chart.radius (R j).chart.oldEquation (R j).chart.old_regular.left
          (R j).chart.radius_mod_old_regular l (a j) (hL j)
        exact ⟨b,hb⟩
      choose b hb using hRep
      apply (original_coble_actual_Ei_weighted_chart_next_weight_iff K v i (R j).chart l (a j) (b j) (hb j)).mpr
      intro k
      have hk : 2*k.val ≤ l := by omega
      obtain ⟨s,hs,_⟩ := original_coble_extending_weighted_symbol_global_section K v i d q t l k.val hk m R hCover b hb
      let e := nativeGlobalLinearHomSectionsEquiv
        (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
        (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k.val)
      let n := e.symm s
      have hn : n = 0 :=
        original_coble_actual_weighted_total_coefficient_Hom_zero_below_t K v i d q varpi t l k.val hd hk hl eZ n
      let U : (E K i).Opens := W K v i d q t (R j)
      let M : (E K i).Modules := H K v i d q t l k.val
      let F : Γ(M,U) := originalCobleActualEiWeightedNativeHomFrame K v i d q t l k.val (R j).chart
        (R j).sourceFrame (R j).targetFrame
      let c : Γ(E K i,U) := originalCobleActualEiWeightedResidueRead K v i (R j).chart (b j k.val)
      have hN := nativeGlobalLinearHomSectionsEquiv_restrict
        (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
        (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k.val) n U
      have hns : e n = s := Equiv.apply_symm_apply _ _
      rw [show nativeGlobalLinearHomSectionsEquiv
        (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
        (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k.val) n = s from hns,
        hs j,hn,Functor.map_zero] at hN
      have hc : c • F = 0 := hN
      have hB := original_coble_actual_Ei_weighted_native_Hom_frame_is_basis K v i d q t l k.val (R j).chart
        (R j).sourceFrame (R j).targetFrame U le_rfl
      have hId : M.presheaf.map (homOfLE (le_rfl : U ≤ U)).op F = F := by
        have hi : homOfLE (le_rfl : U ≤ U) = 𝟙 U := Subsingleton.elim _ _
        rw [hi,op_id]
        exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) F
      change Function.Bijective (fun r : Γ(E K i,U) => r • M.presheaf.map (homOfLE (le_rfl : U ≤ U)).op F) at hB
      rw [hId] at hB
      have hcz : c = 0 := hB.injective (hc.trans (zero_smul _ F).symm)
      exact hcz
  exact hInd t le_rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
