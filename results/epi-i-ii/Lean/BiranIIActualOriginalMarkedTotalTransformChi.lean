import BiranIIActualOriginalMarkedStageChiCanonicalCoefficients
import BiranIIActualOriginalTotalTransformPairingRR

/-! Paper II, Lemma 4.4. On the actual fixed arbitrary marked plane blowup tower (including
infinitely near centers), every literal total transform marking has the genuine Euler
characteristic coefficients 1,3,1. They are derived by the actual marked-stage signed Euler
calculation and the actual original plane. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalPlaneNonnegativeEulerInputs BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_marked_total_transform_roster_chi
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E) :
    OriginalTotalTransformBasisInput k π n H E ∧
      let _ : X.Over (Spec (.of k)) := ⟨π⟩
      let χ (a : LineBundleClass X) := LineBundleClass.eulerCharBelow k a 3
      χ 1 = 1 ∧ χ H - χ H⁻¹ = 3 ∧ ∀ i, χ (E i) - χ ((E i)⁻¹) = 1 := by
  classical
  induction hRoster with
  | base =>
    let P := originalPlane k
    let π₀ : P ⟶ Spec (.of k) := Proj.toSpecCoeff (grade k)
    let _ : P.Over (Spec (.of k)) := ⟨π₀⟩
    let H := originalPlaneHyperplaneClass k
    obtain ⟨hInt,hProper,hSmooth,hProj,hGen,hSelf,hTwo⟩ :=
      actual_original_plane_total_transform_base k
    have hBasis : OriginalTotalTransformBasisInput k π₀ 0 H (fun i => Fin.elim0 i) := by
      unfold OriginalTotalTransformBasisInput
      refine ⟨hInt,hProper,hSmooth,hProj,?_,hSelf,?_,?_,?_,?_⟩
      · intro a
        obtain ⟨d,hd⟩ := hGen a
        exact ⟨d,fun i => Fin.elim0 i,by simpa using hd⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro d hd w L hL
        exact hTwo d hd L (by simpa using hL)
    let _ : IsIntegral P := hInt
    let _ : IsProper π₀ := hProper
    let _ : SmoothOfRelativeDimension 2 π₀ := hSmooth
    let _ : Smooth π₀ := SmoothOfRelativeDimension.smooth 2 π₀
    let _ : P.IsProjectiveOver k := hProj
    have hFact (x : P) : UniqueFactorizationMonoid (P.presheaf.stalk x) := by
      let _ := isRegularLocalRing_stalk_of_smooth π₀ x
      infer_instance
    let _ : ∀ x : P, UniqueFactorizationMonoid (P.presheaf.stalk x) := hFact
    have hDim : topologicalKrullDim P ≤ 2 :=
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension π₀ (n := 2)).le
    let χ (a : LineBundleClass P) := LineBundleClass.eulerCharBelow k a 3
    have hχN (d : ℕ) : χ (H ^ (d : ℤ)) = ((d+2).choose 2 : ℤ) := by
      let Q : InvertibleSheaf P := ⟨Proj.twistingSheaf (grade k) (d : ℤ),
        actual_native_cofinal_line_isInvertible _ (actual_original_plane_nonnegative_cofinal k d)⟩
      have hQ : mk Q = H ^ (d : ℤ) := actual_original_plane_twist_class k d
      change LineBundleClass.eulerCharBelow k (H ^ (d : ℤ)) 3 = _
      rw [← hQ,LineBundleClass.eulerCharBelow_mk]
      exact actual_original_plane_nonnegative_euler k d 1
    have hχ0 := hχN 0
    change χ (H ^ (0 : ℤ)) = 1 at hχ0
    rw [zpow_zero] at hχ0
    have hχ1 := hχN 1
    change χ (H ^ (1 : ℤ)) = 3 at hχ1
    rw [zpow_one] at hχ1
    have hPair : classIntersectionNumber k P H H⁻¹ = -1 := by
      rw [classIntersectionNumber_inv_right k hDim,hSelf]
    rw [classIntersectionNumber_eq,inv_inv,inv_mul_cancel] at hPair
    change χ 1 - χ H⁻¹ - χ H + χ 1 = -1 at hPair
    have hH : χ H - χ H⁻¹ = 3 := by omega
    exact ⟨hBasis,hχ0,hH,fun i => Fin.elim0 i⟩
  | @step Y π n r T m hp distinct H E _hPrior hCart ih =>
    obtain ⟨hBasis,hχPrior⟩ := ih
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    have hGeom := hBasis
    unfold OriginalTotalTransformBasisInput at hGeom
    obtain ⟨hIntY,hPropY,hSmoothY,_hProjY,_hGen,_hSelf,_hCross,_hDiag,_hOther,_hTwo⟩ := hGeom
    let _ : IsIntegral Y := hIntY
    let _ : IsProper π := hPropY
    let _ : SmoothOfRelativeDimension 2 π := hSmoothY
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let χY (a : LineBundleClass Y) := LineBundleClass.eulerCharBelow k a 3
    let χX (a : LineBundleClass X) := LineBundleClass.eulerCharBelow k a 3
    let H' := LineBundleClass.pullback β H
    let E' : Fin (n+r) → LineBundleClass X :=
      Fin.addCases (fun i => LineBundleClass.pullback β (E i))
        (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹)
    have hχPrior' : χY 1 = 1 ∧ χY H - χY H⁻¹ = 3 ∧
        ∀ i, χY (E i) - χY ((E i)⁻¹) = 1 := hχPrior
    obtain ⟨h0,hH,hE⟩ := hχPrior'
    obtain ⟨hCart',hNew⟩ :=
      actual_original_marked_stage_extend_total_transform_basis π H E hBasis m hp distinct
    have hCartEq : hCart' = hCart := Subsingleton.elim _ _
    subst hCart'
    obtain ⟨hPull,hEx⟩ := actual_original_marked_stage_chi_canonical_coefficients
      π m hp distinct hCart
    have hUnit := hPull (1 : LineBundleClass Y)
    rw [LineBundleClass.pullback_one] at hUnit
    have hHP : χX H' = χY H := hPull H
    have hHN : χX H'⁻¹ = χY H⁻¹ := by
      change χX ((LineBundleClass.pullback β H)⁻¹) = _
      rw [← LineBundleClass.pullback_inv]
      exact hPull H⁻¹
    have hLeft (i : Fin n) : E' (Fin.castAdd r i) = LineBundleClass.pullback β (E i) :=
      Fin.addCases_left i
    have hRight (j : Fin r) : E' (Fin.natAdd n j) = (mk (hCart j).toInvertibleSheaf)⁻¹ :=
      Fin.addCases_right j
    have hSplit (i : Fin (n+r)) :
        (∃ a : Fin n, i = Fin.castAdd r a) ∨ (∃ b : Fin r, i = Fin.natAdd n b) :=
      Fin.addCases (fun a => Or.inl ⟨a,rfl⟩) (fun b => Or.inr ⟨b,rfl⟩) i
    have hActual : χX 1 = 1 ∧ χX H' - χX H'⁻¹ = 3 ∧
        ∀ i, χX (E' i) - χX ((E' i)⁻¹) = 1 := by
      refine ⟨hUnit.trans h0,by rw [hHP,hHN,hH],?_⟩
      intro i
      rcases hSplit i with ⟨a,rfl⟩ | ⟨b,rfl⟩
      · have hP : χX (E' (Fin.castAdd r a)) = χY (E a) := by
          rw [hLeft]
          exact hPull (E a)
        have hN : χX ((E' (Fin.castAdd r a))⁻¹) = χY ((E a)⁻¹) := by
          rw [hLeft,← LineBundleClass.pullback_inv]
          exact hPull ((E a)⁻¹)
        rw [hP,hN,hE]
      · rw [hRight]
        have h : χX ((mk (hCart b).toInvertibleSheaf)⁻¹) = χX 1 ∧
            χX (((mk (hCart b).toInvertibleSheaf)⁻¹)⁻¹) = χX 1 - 1 := hEx b
        omega
    exact ⟨hNew,hActual⟩

theorem actual_original_marked_total_transform_rr_explicit
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∀ (d : ℤ) (m : Fin n → ℤ),
      2*LineBundleClass.eulerCharBelow k (H^d * ∏ i, E i ^ (-m i)) 3 =
        d*d + 3*d + 2 - ∑ i, m i*(m i+1) := by
  classical
  intro overX d m
  let _ : X.Over (Spec (.of k)) := overX
  let χ (a : LineBundleClass X) := LineBundleClass.eulerCharBelow k a 3
  obtain ⟨hBasis,hABC⟩ := actual_original_marked_total_transform_roster_chi hRoster
  have hABC' : χ 1 = 1 ∧ χ H - χ H⁻¹ = 3 ∧
      ∀ i, χ (E i) - χ ((E i)⁻¹) = 1 := hABC
  obtain ⟨h0,hH,hE⟩ := hABC'
  obtain ⟨_hBij,_hPair,hRR⟩ := actual_original_total_transform_pairing_rr π H E hBasis
  have h : 2*χ (H^d * ∏ i, E i ^ (-m i)) =
      2*χ 1 + (d*d - ∑ i, m i*m i) +
      (d*(χ H - χ H⁻¹) - ∑ i, m i*(χ (E i)-χ ((E i)⁻¹))) := hRR d m
  rw [h0,hH] at h
  have hLin : (∑ i,m i*(χ (E i)-χ ((E i)⁻¹))) = ∑ i,m i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hE,mul_one]
  rw [hLin] at h
  have hSum : (∑ i,m i*(m i+1)) = (∑ i,m i*m i)+(∑ i,m i) := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib]
  change 2*χ (H^d * ∏ i, E i ^ (-m i)) = _
  rw [h,hSum]
  ring

end
end BiranII.JointOrdinary
