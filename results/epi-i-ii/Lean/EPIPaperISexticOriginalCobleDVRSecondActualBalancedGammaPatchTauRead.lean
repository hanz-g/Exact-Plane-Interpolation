import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchDeltaRead
import EPIPaperISexticOriginalCobleDVRSecondActualConormalEulerTauCoordinates

/-! The actual global tau-class has the required literal coordinates
on every original paired Gamma patch. Finite: (-y²,1). Reciprocal:
(-1,x²). The actual moving row data and actual binary axis read
identify the coefficients, not an arbitrary balanced splitting. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualConormalEulerRowLinearBasis
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : A₀ K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : A₀ K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : A₀ K) (r : Q K A) (s : P K A r)
private abbrev C (b : Bool) := OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s b
private abbrev V {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchAffine K A r s S
private abbrev W {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchOpen K A r s S
private abbrev z {b : Bool} (S : C K A r s b) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaPatchClass K A r s S i
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev R (U : (Y K).affineOpens) := Γ(Y K,U.val)
private abbrev J (U : (Y K).affineOpens) := (I K).ideal U
private abbrev D (U : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) U
private abbrev q (U : (Y K).affineOpens) := Ideal.Quotient.mk (J K U)
private abbrev σ (U : (Y K).affineOpens) := originalCobleDVRSecondActualConormalQuotientStructureRingIso K (v K) U
private abbrev τ := originalCobleDVRSecondConormalGlobalTauArrow K (v K)
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev Daxis (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev δ := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev δ' := originalCobleDVRActualGammaAReciprocalEulerDelta K A
private abbrev Δ {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchDelta K A r s S

private theorem actual_patch_tau_read_delta {b : Bool} (S : C K A r s b) :
    (τ K).app (W K A r s S) (1 : Γ(G K,W K A r s S)) =
      if b then (show Γ(G K,W K A r s S) from σ K (V K A r s S) (Δ K A r s S)) • z K A r s S 1-z K A r s S 0
      else z K A r s S 1-(show Γ(G K,W K A r s S) from σ K (V K A r s S) (Δ K A r s S)) • z K A r s S 0 := by
  cases S with
  | finite hb X =>
    subst b
    let l : Fin 2 → R K (U K A) := fun i => (X i).right
    let m : Fin 2 → R K (U K A) := fun i => (X i).left
    let Z : Fin 2 → J K (U K A) := fun i => ⟨(X i).index.val,(X i).index.property.1⟩
    let t := originalCobleDVRSecondActualGammaAConormalFinitePair K A r
    have hZ (i : Fin 2) : (Z i).val=l i*r.t.val+m i*r.s.val :=
      (X i).index_eq.trans (add_comm _ _)
    have hCoeff (i : Fin 2) :
        (q K (U K A) (l i),q K (U K A) (m i)) =
        EulerConormalRowCoefficients false i (1:D K (U K A)) 0 (δ K A) := by
      fin_cases i
      · apply Prod.ext
        · simpa [EulerConormalRowCoefficients,l] using (X 0).right_read
        · simpa [EulerConormalRowCoefficients,m] using (X 0).left_read
      · apply Prod.ext
        · simpa [EulerConormalRowCoefficients,l] using (X 1).right_read
        · simpa [EulerConormalRowCoefficients,m] using (X 1).left_read
    exact original_Coble_DVR_second_actual_conormal_Euler_tau_coordinates K (v K)
      t false 1 0 (δ K A) Z l m hZ hCoeff
  | reciprocal hb X =>
    subst b
    let l : Fin 2 → R K (U K A) := fun i => (X i).right
    let m : Fin 2 → R K (U K A) := fun i => (X i).left
    let Z : Fin 2 → J K (U K A) := fun i => ⟨(X i).index.val,(X i).index.property.1⟩
    let t := originalCobleDVRSecondActualGammaAConormalReciprocalPair K A r s
    have hZ (i : Fin 2) : (Z i).val=l i*r.t.val+m i*s.s.val :=
      (X i).index_eq.trans (add_comm _ _)
    have hCoeff (i : Fin 2) :
        (q K (U K A) (l i),q K (U K A) (m i)) =
        EulerConormalRowCoefficients true i (1:D K (U K A)) 0 (δ' K A) := by
      fin_cases i
      · apply Prod.ext
        · simpa [EulerConormalRowCoefficients,l] using (X 0).right_read
        · simpa [EulerConormalRowCoefficients,m] using (X 0).left_read
      · apply Prod.ext
        · simpa [EulerConormalRowCoefficients,l] using (X 1).right_read
        · simpa [EulerConormalRowCoefficients,m] using (X 1).left_read
    exact original_Coble_DVR_second_actual_conormal_Euler_tau_coordinates K (v K)
      t true 1 0 (δ' K A) Z l m hZ hCoeff
  | offA T X =>
    let l : Fin 2 → R K T.r.U := fun i => (X i).right
    let m : Fin 2 → R K T.r.U := fun i => (X i).left
    let Z : Fin 2 → J K T.r.U := fun i => ⟨(X i).index.val,(X i).index.property.1⟩
    let d := (originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b T)
      (originalCobleDVRSecondAxisEulerNumerator K b) * (↑(T.d⁻¹) : D K T.r.U)
    let e := ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b T) Polynomial.X)^2
    have hZ (i : Fin 2) : (Z i).val=l i*T.r.tτ.val+m i*T.r.tg.val :=
      (X i).index_eq.trans (add_comm _ _)
    have hCoeff (i : Fin 2) : (q K T.r.U (l i),q K T.r.U (m i)) =
        EulerConormalRowCoefficients b i (T.a:D K T.r.U) d e := by
      cases b <;> fin_cases i
      · exact Prod.ext (X 0).right_read (X 0).left_read
      · exact Prod.ext (X 1).right_read (X 1).left_read
      · exact Prod.ext (X 0).right_read (X 0).left_read
      · exact Prod.ext (X 1).right_read (X 1).left_read
    exact original_Coble_DVR_second_actual_conormal_Euler_tau_coordinates K (v K)
      T.r b (T.a:D K T.r.U) d e Z l m hZ hCoeff

theorem original_Coble_DVR_second_actual_balanced_Gamma_patch_tau_coordinates
    {b : Bool} (S : C K A r s b) :
    let hW : W K A r s S≤(E K)⁻¹ᵁ Daxis K (k b) :=
      original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S
    let e := (originalCobleActualBalancedGammaBinaryAxisCoordinate K (k b) (W K A r s S) hW)^2
    (τ K).app (W K A r s S) (1 : Γ(G K,W K A r s S)) =
      if b then e • z K A r s S 1-z K A r s S 0
      else z K A r s S 1-e • z K A r s S 0 := by
  intro hW e
  exact (actual_patch_tau_read_delta K A r s S).trans
    (congrArg (fun a : Γ(G K,W K A r s S) =>
      if b then a • z K A r s S 1-z K A r s S 0
      else z K A r s S 1-a • z K A r s S 0)
      (original_Coble_DVR_second_actual_balanced_Gamma_patch_delta_read K A r s S))

end EPIPaperISexticProj.E0AlgebraicSpecialization
