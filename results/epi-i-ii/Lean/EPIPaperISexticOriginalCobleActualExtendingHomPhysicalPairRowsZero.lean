import EPIPaperISexticOriginalCobleActualEiNativePointwisePairCalibration
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueSameFieldResidue
import EPIPaperISexticOriginalCoblePhysicalPairsToInverseRows

/-! Feed the two coupled contact equations into the inverse-row criterion.
One set of common data and one cubic per marked point works for every k. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := Scheme.Modules.pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  Scheme.Modules.pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t p₀
private abbrev read (d t : ℕ) (m : A K t ⟶ B K d) :=
  originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m)
private abbrev a (i : ActualE0PairIndex) (b : Bool) := originalCobleEulerAllBranchParameter K (b,i)
private abbrev H (i : ActualE0PairIndex) (b : Bool) := paramPolynomial (RingHom.id K) (a K i b) (formA K)
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev R (i : ActualE0PairIndex) := originalCobleCubicOtherBranchProduct K i
private abbrev ell (d : ℕ) := originalCobleActualPlaneCutXzeroScalar K d
private abbrev Cubic (i : Fin 10) := OriginalCobleEiPhysicalCubicCalibrationData K (v K) i

private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev pt (i : Fin 10) (b : Bool) :=
  originalCobleGammaAOrderedContactToExceptional K (b,originalCobleFinTenOrder i)
private abbrev l (i : Fin 10) := CategoryTheory.Limits.pullback.fst
  (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev z₀ : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩

theorem original_Coble_actual_extending_Hom_physical_pair_rows_zero
    (d t h p : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h)
    (m : A K t ⟶ B K d) (F : OriginalCobleOldWeightedPolynomialSpace K h (d/6) t)
    (hF : F.val=read K d t m) :
    originalCobleOppositeManuscriptPairRowsLinear K h p t (d%6) u₀
      (originalCobleActualInverseWeightedSpaceLinear K h (d/6) p t u₀ ht hN F).val=0 := by
  classical
  -- The same actual eleven fields are chosen once globally; all native
  -- top applications below see the five native field variables directly.
  obtain ⟨⟨ge,ghe,gx,ghx,ghu,gRadius,gOld,gJ,gI,gRegular,gRead⟩⟩ :=
    exists_original_coble_actual_Euler_physical_common_data K
  let G : OriginalCobleActualEulerPhysicalCommonData K :=
    ⟨ge,ghe,gx,ghx,ghu,gRadius,gOld,gJ,gI,gRegular,gRead⟩
  let C : ∀ i : Fin 10, Cubic K i :=
    fun i => Classical.choice (exists_original_coble_Ei_physical_cubic_calibration_data K (v K) i)
  let D : ∀ i : Fin 10, OriginalCobleEiPhysicalPairGlobalData K i d t m :=
    fun i => Classical.choice (exists_original_coble_actual_Ei_physical_pair_global_data K i d t m)
  let κ (i : ActualE0PairIndex) : K := (C (originalCobleFinTenOrder.symm i)).κ
  have hκ (i : ActualE0PairIndex) : κ i≠0 := (C (originalCobleFinTenOrder.symm i)).κ_ne
  have hd : d=6*(d/6)+d%6 := (Nat.mod_add_div d 6).symm.trans (Nat.add_comm _ _)
  let hP := original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t p₀
  let rawA := originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) ghu (Q K).s t
  let rawB := originalCobleActualSecondGammaAFiniteRawTargetFrame K d gx ghx
  apply original_Coble_physical_pairs_zero_on_actual_inverse_rows K d h (d/6) p t (d%6) u₀
    hd ht hN F (ell K d) κ hκ
  intro i k hk
  let j := originalCobleFinTenOrder.symm i
  let k₀ : Fin (t/2+1) := ⟨k,Nat.lt_succ_iff.mpr (hk.trans (min_le_right h (t/2)))⟩
  have hj : originalCobleFinTenOrder j=i := originalCobleFinTenOrder.apply_symm_apply i
  -- One actual common old cubic neighbourhood, same C(j) and same G.
  -- The refinement choice does not depend on k.
  let oldV := originalCobleOldEiCubicContactNeighbourhood K j (C j).c
  have hMem (b : Bool) : l K j (pt K j b (z₀ K))∈oldV :=
    original_coble_old_Ei_cubic_contact_neighbourhood_contains K j (C j).c
      (C j).cubic_node_ne (C j).a (C j).ha (pt K j b (z₀ K))
  have hRefinement :=
    exists_original_coble_actual_Euler_both_principal_prescribed_contacts_in_old_neighbourhood
      K d t (P₀ K d t) hP ge ghe j oldV hMem gRadius gOld gJ gI rawA rawB
  let r := Classical.choose hRefinement
  have hFields := Classical.choose_spec hRefinement
  let Dg := D j
  have hD (b : Bool) : branchPointEval K (a K (originalCobleFinTenOrder j) b) (r b).data.d≠0 :=
    (original_coble_branch_field_point_mem_basicOpen_iff K
      (a K (originalCobleFinTenOrder j) b) (z₀ K) (r b).data.d).mp (r b).data.contains
  let hV (b : Bool) := Classical.choose
    (Stage16NativeContactReadback.stage16_actual_contact_same_field_residue
      K G j d t b (r b) (hD b))

  obtain ⟨c₀,raw,hTopPair,hCal⟩ :=
    original_coble_actual_Ei_native_pointwise_pair_calibration_of_prescribed_contacts
      K ge ghe gx ghx ghu gRadius gOld gJ gI gRegular gRead
      j (C j) d t r hFields m Dg hV k₀
  refine ⟨c₀,raw,?_,?_⟩
  · intro b
    have hh : (PowerSeries.coeff t (branchSeriesMap K (a K (originalCobleFinTenOrder j) b) (read K d t m))).coeff k =
        (ell K d*(H K (originalCobleFinTenOrder j) b)^d)*raw b*
          ((P K).derivative.eval (a K (originalCobleFinTenOrder j) b))^(t-2*k) := hTopPair b
    rw [hj,←hF] at hh
    exact hh
  · intro b
    have hh : c₀=ell K d*((H K (originalCobleFinTenOrder j) b)^6)^(d/6)*
        ((((H K (originalCobleFinTenOrder j) b)^6)*
          ((C j).κ*(R K (originalCobleFinTenOrder j)).eval (a K (originalCobleFinTenOrder j) b)/
            (H K (originalCobleFinTenOrder j) b)^3)^2)⁻¹)^k*raw b := hCal b
    rw [hj] at hh
    exact hh
end EPIPaperISexticProj.E0AlgebraicSpecialization
