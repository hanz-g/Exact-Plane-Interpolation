import EPIPaperISexticOriginalCobleDVRSecondEiCofinalBranchEquations
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedOrderEveryChartActualCubic
import EPIPaperISexticOriginalCobleDVRSecondEiWBranchOrderTransfer

/-! On the actual common physical branch of W and the original
labelled old E_i, the extending section has the required literal
branch series weight. Choose a genuine cofinal total-family chart,
use the proved every-chart induction with the SAME actual cubic
frame F/C², then transfer using that exact ring map. Only the
physical original point and radial/slope equations are arguments. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open EPI.ActualAffinePolynomialCommonRefinement EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)

theorem original_coble_actual_extending_W_branch_weight_from_physical_contact
    (i : Fin 10) (d t : ℕ) (P₀ : P K v d t) (T : (S₂ K v).affineOpens)
    (a : K) (z : Spec (CommRingCat.of K)) (y : E K i) (D : H K)
    (hx : originalCobleActualWPolynomialFullToSecond K v d t P₀
        (Spec.map (CommRingCat.ofHom (branchPointEval K a)) z) =
      originalCobleActualEiToSecond K v i y)
    (hy : originalCobleActualEiToSecond K v i y ∈ T.val)
    (hD : branchPointEval K a D ≠ 0)
    (gOld : Spec (CommRingCat.of (L K D)) ⟶ T.val.toScheme)
    (hgOld : gOld ≫ T.val.ι = localizationArrow D ≫ originalCobleActualWPolynomialFullToSecond K v d t P₀)
    (u₀ v₀ : Γ(S₂ K v,T.val))
    (hJ : (J K v).ideal T = Ideal.span {u₀})
    (hV : (V K v).ideal T = Ideal.span {v₀})
    (rad slope : (L K D)ˣ)
    (hR : originalCobleActualEiCommonWChartRingMap K D T.val gOld u₀ =
      algebraMap (H K) (L K D) (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : originalCobleActualEiCommonWChartRingMap K D T.val gOld v₀ =
      algebraMap (H K) (L K D) (Z K-(Y K)^2)*↑slope)
    (m : A K v t ⟶ B K v d) :
    (branchParameter K)^t ∣
      branchSeriesMap K a (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)) := by
  let x := Spec.map (CommRingCat.ofHom (branchPointEval K a)) z
  have hDx : x ∈ PrimeSpectrum.basicOpen D :=
    (original_coble_branch_field_point_mem_basicOpen_iff K a z D).mpr hD
  obtain ⟨r⟩ := exists_original_coble_actual_Ei_cofinal_branch_refinement
    K v i d t P₀ T.val x y D hx hy hDx
  obtain ⟨hD',β,δ,hR',hS'⟩ := original_coble_actual_cofinal_branch_equations_from_ambient
    K v i d t P₀ T a z D r gOld hgOld u₀ v₀ hJ hV rad slope hR hS
  have hd : d=d%6+6*(d/6) := (Nat.mod_add_div d 6).symm
  have hWeight := original_coble_actual_extending_weighted_order_on_every_chart_with_its_own_cubic
    K v i d (d/6) (d%6) t hd m r.r
  exact original_coble_actual_weighted_Ei_coefficient_gives_W_branch_order
    K v i d t r.r P₀ a r.data.d hD' r.data.f
    (original_coble_actual_Ei_cofinal_branch_common_arrow K v i d t P₀ T.val x D r)
    β δ hR' hS' m hWeight

end EPIPaperISexticProj.E0AlgebraicSpecialization
