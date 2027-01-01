import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchNativeFrame
import EPIPaperISexticOriginalCobleDVRSecondActualConormalOldImageRestrictedBasis

/-! The selected old image of the two true normalized Euler classes
is an actual quotient line basis: finite row 0, reciprocal row 1.
On all smaller real first-family affines the chosen g-coefficient
is a unit from the identical row ancestry. -/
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


private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K (v K)
private abbrev jSel (b : Bool) : Fin 2 := if b then 1 else 0

theorem original_Coble_DVR_second_actual_balanced_Gamma_old_patch_restricted_basis
    {b : Bool} (S : C K A r s b) (L : (Y K).affineOpens) (h : L≤V K A r s S)
    (x : Y K) (hx : x∈L.val) :
    let j : W' K L⟶W K A r s S :=
      (Opens.map (c K).base).map (homOfLE (show L.val≤(V K A r s S).val from h))
    Function.Bijective (fun a : Γ(G K,W' K L) =>
      a • (p K).app (W' K L) ((M K).presheaf.map j.op (z K A r s S (jSel b)))) := by
  cases S with
  | finite hb X =>
    subst b
    let e := X 0
    let Z : J K (U₀ K A) := ⟨e.index.val,e.index.property.1⟩
    let t := originalCobleDVRSecondActualGammaAConormalFinitePair K A r
    have hZ : Z.val=e.right*r.t.val+e.left*r.s.val :=
      e.index_eq.trans (add_comm _ _)
    have hU : q K (U₀ K A) e.left=(↑(1:(D K (U₀ K A))ˣ):D K (U₀ K A)) := e.left_read
    exact original_Coble_DVR_second_actual_old_conormal_restricted_unit_row_basis
      K (v K) t L h x hx Z e.right e.left 1 hZ hU
  | reciprocal hb X =>
    subst b
    let e := X 1
    let Z : J K (U₀ K A) := ⟨e.index.val,e.index.property.1⟩
    let t := originalCobleDVRSecondActualGammaAConormalReciprocalPair K A r s
    have hZ : Z.val=e.right*r.t.val+e.left*s.s.val :=
      e.index_eq.trans (add_comm _ _)
    have hU : q K (U₀ K A) e.left=(↑(1:(D K (U₀ K A))ˣ):D K (U₀ K A)) := e.left_read
    exact original_Coble_DVR_second_actual_old_conormal_restricted_unit_row_basis
      K (v K) t L h x hx Z e.right e.left 1 hZ hU
  | offA T X =>
    cases b
    · let e := X 0
      let Z : J K T.r.U := ⟨e.index.val,e.index.property.1⟩
      have hZ : Z.val=e.right*T.r.tτ.val+e.left*T.r.tg.val := e.index_eq.trans (add_comm _ _)
      have hU : q K T.r.U e.left=(T.a:D K T.r.U) := e.left_read
      exact original_Coble_DVR_second_actual_old_conormal_restricted_unit_row_basis
        K (v K) T.r L h x hx Z e.right e.left T.a hZ hU
    · let e := X 1
      let Z : J K T.r.U := ⟨e.index.val,e.index.property.1⟩
      have hZ : Z.val=e.right*T.r.tτ.val+e.left*T.r.tg.val := e.index_eq.trans (add_comm _ _)
      have hU : q K T.r.U e.left=(T.a:D K T.r.U) := e.left_read
      exact original_Coble_DVR_second_actual_old_conormal_restricted_unit_row_basis
        K (v K) T.r L h x hx Z e.right e.left T.a hZ hU

end EPIPaperISexticProj.E0AlgebraicSpecialization
