import EPIPaperISexticOriginalCobleDVRSecondActualConormalEulerPairNativeBasis

/-! The literal global tau-class arrow on the original Gamma, read
in ANY of the genuine normalized Euler row frames. The finite row
coordinates are (-delta,1), the reciprocal coordinates (-1,delta),
with delta the actual squared binary coordinate in the centre
quotient. The same actual native (tau,g) frame proves this, not a
new chosen splitting. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualConormalEulerRowLinearBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
private abbrev R := Γ(Y K v,r.U.val)
private abbrev J := (I K v).ideal r.U
private abbrev Q := R K v r ⧸ J K v r
private abbrev W := (c K v)⁻¹ᵁ r.U.val
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev B := Γ(G K,W K v r)
private abbrev σ := originalCobleDVRSecondActualConormalQuotientStructureRingIso K v r.U
private abbrev q := Ideal.Quotient.mk (J K v r)
private abbrev e := originalCobleDVRSecondActualConormalPairNativeLinearFrame K v r
private abbrev z := originalCobleDVRSecondActualNativeConormalClass K v r.U
private abbrev τ := originalCobleDVRSecondConormalGlobalTauArrow K v

private theorem coefficients_map {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (b : Bool) (i : Fin 2) (a c δ : A) :
    (f (EulerConormalRowCoefficients b i a c δ).1,
     f (EulerConormalRowCoefficients b i a c δ).2) =
      EulerConormalRowCoefficients b i (f a) (f c) (f δ) := by
  cases b <;> fin_cases i <;> simp [EulerConormalRowCoefficients]

private theorem finite_tau_coordinates {A : Type u} [CommRing A] (a c δ : A) :
    EulerConormalRowCoefficients false 1 a c δ -
      δ • EulerConormalRowCoefficients false 0 a c δ = (1,0) := by
  apply Prod.ext <;> simp [EulerConormalRowCoefficients,smul_eq_mul]

private theorem reciprocal_tau_coordinates {A : Type u} [CommRing A] (a c δ : A) :
    δ • EulerConormalRowCoefficients true 1 a c δ -
      EulerConormalRowCoefficients true 0 a c δ = (1,0) := by
  apply Prod.ext <;> simp [EulerConormalRowCoefficients,smul_eq_mul]
  ring

theorem original_Coble_DVR_second_actual_conormal_Euler_tau_coordinates
    (b : Bool) (u a δ : Q K v r)
    (X : Fin 2 → J K v r) (l m : Fin 2 → R K v r)
    (hX : ∀ i, (X i).val=l i*r.tτ.val+m i*r.tg.val)
    (hCoeff : ∀ i, (q K v r (l i),q K v r (m i)) =
      EulerConormalRowCoefficients b i u a δ) :
    (τ K v).app (W K v r) (1:B K v r) =
      if b then (σ K v r δ) • z K v r (X 1)-z K v r (X 0)
      else z K v r (X 1)-(σ K v r δ) • z K v r (X 0) := by
  let _ : Module (B K v r) Γ(M K v,W K v r) := inferInstance
  let e' : (B K v r × B K v r) ≃ₗ[B K v r] Γ(M K v,W K v r) := e K v r
  let f : Q K v r →+* B K v r := (σ K v r).toRingHom
  let X' (i : Fin 2) := EulerConormalRowCoefficients b i (f u) (f a) (f δ)
  have hRead (i : Fin 2) : z K v r (X i)=e' (X' i) := by
    have h₀ := original_Coble_DVR_second_actual_conormal_native_row_frame_read K v r
      (l i) (m i) (X i) (hX i)
    have h₁ := congrArg (fun p : Q K v r × Q K v r => (f p.1,f p.2)) (hCoeff i)
    have h₂ := coefficients_map f b i u a δ
    exact h₀.trans (congrArg e' (h₁.trans h₂))
  have hτ : (τ K v).app (W K v r) (1:B K v r)=e' (1,0) :=
    (original_Coble_DVR_second_actual_conormal_tau_pair_value K v r).trans
      (original_Coble_DVR_second_actual_conormal_pair_native_linear_frame_generators K v r).1.symm
  cases b
  · change (τ K v).app (W K v r) (1:B K v r) =
      z K v r (X 1)-(f δ) • z K v r (X 0)
    have h : X' 1-(f δ) • X' 0=(1,0) := finite_tau_coordinates (f u) (f a) (f δ)
    exact hτ.trans ((congrArg e' h.symm).trans
      ((e'.map_sub _ _).trans
        (congrArg₂ (·-·) (hRead 1).symm
          ((e'.map_smul (f δ) (X' 0)).trans (congrArg (f δ • ·) (hRead 0).symm)))))
  · change (τ K v).app (W K v r) (1:B K v r) =
      (f δ) • z K v r (X 1)-z K v r (X 0)
    have h : (f δ) • X' 1-X' 0=(1,0) := reciprocal_tau_coordinates (f u) (f a) (f δ)
    exact hτ.trans ((congrArg e' h.symm).trans
      ((e'.map_sub _ _).trans
        (congrArg₂ (·-·)
          ((e'.map_smul (f δ) (X' 1)).trans (congrArg (f δ • ·) (hRead 1).symm))
          (hRead 0).symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
