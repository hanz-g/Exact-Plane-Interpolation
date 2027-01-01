import EPIPaperISexticOriginalCobleDVRSecondActualConormalQuotientFrameRead
import EPIActualConormalEulerRowLinearBasis

/-! Bind invertibility of the actual normalized Euler row coefficient
matrix to the verified original native (tau,g) basis. The coefficients
are the very same original affine centre quotient and the row elements
are genuine included first-family ideal elements; no chosen geometric
basis or replacement scalar ring is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules EPI.ActualConormalEulerRowLinearBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
private theorem EulerCoefficients_map {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (b : Bool) (i : Fin 2) (a c δ : A) :
    (f (EulerConormalRowCoefficients b i a c δ).1,
     f (EulerConormalRowCoefficients b i a c δ).2) =
      EulerConormalRowCoefficients b i (f a) (f c) (f δ) := by
  cases b <;> fin_cases i <;> simp [EulerConormalRowCoefficients]

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
private abbrev R := Γ(Y K v,r.U.val)
private abbrev J := (I K v).ideal r.U
private abbrev Q := R K v r ⧸ J K v r
private abbrev W := (c K v) ⁻¹ᵁ r.U.val
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev B := Γ(G K,W K v r)
private abbrev σ := originalCobleDVRSecondActualConormalQuotientStructureRingIso K v r.U
private abbrev q := Ideal.Quotient.mk (J K v r)
private abbrev e := originalCobleDVRSecondActualConormalPairNativeLinearFrame K v r
private abbrev z := originalCobleDVRSecondActualNativeConormalClass K v r.U

/-- The *actual* two normalized Euler row sections are a structural-ring
basis whenever their exact original coefficient lifts have the stated
Euler rows in the true centre quotient. The hypothesis is precisely the
already verified physical row-coefficient read of the chosen A/Q/P or
off-A T, not a new independence/regularity assumption. -/
theorem original_Coble_DVR_second_actual_Euler_native_conormal_pair_basis
    (b : Bool) (u : (Q K v r)ˣ) (d δ : Q K v r)
    (X : Fin 2 → J K v r) (l m : Fin 2 → R K v r)
    (hX : ∀ i, (X i).val=l i*r.tτ.val+m i*r.tg.val)
    (hCoeff : ∀ i, (q K v r (l i),q K v r (m i)) =
      EulerConormalRowCoefficients b i (u:Q K v r) d δ) :
    Function.Bijective (fun a : B K v r × B K v r =>
      a.1 • z K v r (X 0)+a.2 • z K v r (X 1)) := by
  let _ : Module (B K v r) Γ(M K v,W K v r) := inferInstance
  let e' : (B K v r × B K v r) ≃ₗ[B K v r] Γ(M K v,W K v r) := e K v r
  let f : Q K v r →+* B K v r := (σ K v r).toRingHom
  let u' : (B K v r)ˣ := Units.map f.toMonoidHom u
  have hU : (u':B K v r)=f (u:Q K v r) := rfl
  have hRead (i : Fin 2) : z K v r (X i) =
      e' (EulerConormalRowCoefficients b i (u':B K v r) (f d) (f δ)) := by
    have h₀ := original_Coble_DVR_second_actual_conormal_native_row_frame_read K v r
      (l i) (m i) (X i) (hX i)
    have h₁ := congrArg (fun p : Q K v r × Q K v r => (f p.1,f p.2)) (hCoeff i)
    have h₂ := EulerCoefficients_map f b i (u:Q K v r) d δ
    have h₃ : (f (q K v r (l i)),f (q K v r (m i))) =
        EulerConormalRowCoefficients b i (u':B K v r) (f d) (f δ) :=
      h₁.trans (h₂.trans (congrArg (fun a => EulerConormalRowCoefficients b i a (f d) (f δ)) hU.symm))
    exact h₀.trans (congrArg e' h₃)
  have h := actual_Euler_conormal_rows_bijective e' b u' (f d) (f δ)
  have hEq : (fun a : B K v r × B K v r =>
      a.1 • z K v r (X 0)+a.2 • z K v r (X 1)) =
      (fun a : B K v r × B K v r =>
      a.1 • e' (EulerConormalRowCoefficients b 0 (u':B K v r) (f d) (f δ))+
      a.2 • e' (EulerConormalRowCoefficients b 1 (u':B K v r) (f d) (f δ))) := by
    funext a
    exact congrArg₂ (·+·) (congrArg (a.1 • ·) (hRead 0)) (congrArg (a.2 • ·) (hRead 1))
  exact (congrArg Function.Bijective hEq).mpr h

end EPIPaperISexticProj.E0AlgebraicSpecialization
