import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchNativeFrame
import EPIPaperISexticOriginalCobleDVRSecondActualConormalEulerPairRestrictedBasis

/-! Every actual paired Gamma patch has its original native Euler basis
on every smaller real first-family affine carrying a point. The exact
literal row coefficients are restricted by the already proved actual
regular-pair theorem, so no quasicoherent or hypothetical frame change
is needed to build a cofinal sheaf isomorphism. -/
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
private abbrev R (U : (Y K).affineOpens) := Γ(Y K,U.val)
private abbrev J (U : (Y K).affineOpens) := (I K).ideal U
private abbrev D (U : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) U
private abbrev q (U : (Y K).affineOpens) := Ideal.Quotient.mk (J K U)
private abbrev W' (U : (Y K).affineOpens) := (c K)⁻¹ᵁ U.val
private abbrev U₀ := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev δ := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev δ' := originalCobleDVRActualGammaAReciprocalEulerDelta K A

theorem original_Coble_DVR_second_actual_balanced_Gamma_patch_restricted_native_basis
    {b : Bool} (S : C K A r s b) (L : (Y K).affineOpens) (h : L≤V K A r s S)
    (x : Y K) (hx : x∈L.val) :
    let j : W' K L⟶W K A r s S :=
      (Opens.map (c K).base).map (homOfLE (show L.val≤(V K A r s S).val from h))
    Function.Bijective (fun a : Γ(G K,W' K L) × Γ(G K,W' K L) =>
      a.1 • (M K).presheaf.map j.op (z K A r s S 0)+
      a.2 • (M K).presheaf.map j.op (z K A r s S 1)) := by
  cases S with
  | finite hb X =>
    let l : Fin 2 → R K (U₀ K A) := fun i => (X i).right
    let m : Fin 2 → R K (U₀ K A) := fun i => (X i).left
    let Z : Fin 2 → J K (U₀ K A) := fun i => ⟨(X i).index.val,(X i).index.property.1⟩
    let t := originalCobleDVRSecondActualGammaAConormalFinitePair K A r
    have hZ (i : Fin 2) : (Z i).val=l i*r.t.val+m i*r.s.val :=
      (X i).index_eq.trans (add_comm _ _)
    have hCoeff (i : Fin 2) :
        (q K (U₀ K A) (l i),q K (U₀ K A) (m i)) =
        EulerConormalRowCoefficients false i (1:D K (U₀ K A)) 0 (δ K A) := by
      fin_cases i
      · apply Prod.ext
        · simpa [EulerConormalRowCoefficients,l] using (X 0).right_read
        · simpa [EulerConormalRowCoefficients,m] using (X 0).left_read
      · apply Prod.ext
        · simpa [EulerConormalRowCoefficients,l] using (X 1).right_read
        · simpa [EulerConormalRowCoefficients,m] using (X 1).left_read
    exact original_Coble_DVR_second_actual_Euler_restricted_native_conormal_basis K (v K)
      t L h x hx false 1 0 (δ K A) Z l m hZ hCoeff
  | reciprocal hb X =>
    let l : Fin 2 → R K (U₀ K A) := fun i => (X i).right
    let m : Fin 2 → R K (U₀ K A) := fun i => (X i).left
    let Z : Fin 2 → J K (U₀ K A) := fun i => ⟨(X i).index.val,(X i).index.property.1⟩
    let t := originalCobleDVRSecondActualGammaAConormalReciprocalPair K A r s
    have hZ (i : Fin 2) : (Z i).val=l i*r.t.val+m i*s.s.val :=
      (X i).index_eq.trans (add_comm _ _)
    have hCoeff (i : Fin 2) :
        (q K (U₀ K A) (l i),q K (U₀ K A) (m i)) =
        EulerConormalRowCoefficients true i (1:D K (U₀ K A)) 0 (δ' K A) := by
      fin_cases i
      · apply Prod.ext
        · simpa [EulerConormalRowCoefficients,l] using (X 0).right_read
        · simpa [EulerConormalRowCoefficients,m] using (X 0).left_read
      · apply Prod.ext
        · simpa [EulerConormalRowCoefficients,l] using (X 1).right_read
        · simpa [EulerConormalRowCoefficients,m] using (X 1).left_read
    exact original_Coble_DVR_second_actual_Euler_restricted_native_conormal_basis K (v K)
      t L h x hx true 1 0 (δ' K A) Z l m hZ hCoeff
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
    exact original_Coble_DVR_second_actual_Euler_restricted_native_conormal_basis K (v K)
      T.r L h x hx b T.a d e Z l m hZ hCoeff

end EPIPaperISexticProj.E0AlgebraicSpecialization
