import EPIPaperISexticOriginalCobleDVRSecondActualConormalEulerPairNativeBasis
import EPIPaperISexticOriginalCobleDVRSecondActualNativeConormalClassRestriction

/-! On any genuine smaller affine first-family regular-pair refinement,
the actual two Euler conormal sections remain a basis. Retain the
literal restricted rows, their original quotient coefficients and the
native section restriction (not just an abstract rank-two module). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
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
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev Vring (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev J (U : (Y K v).affineOpens) := (I K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev W (U : (Y K v).affineOpens) := (c K v)⁻¹ᵁ U.val
private abbrev q (U : (Y K v).affineOpens) := Ideal.Quotient.mk (J K v U)
private abbrev z := originalCobleDVRSecondActualNativeConormalClass K v
variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
variable (V : (Y K v).affineOpens) (h : V≤r.U)
variable (x : Y K v) (hx : x∈V.val)
private abbrev rV := originalCobleDVRSecondActualConormalRestrictedPair K v r V h x hx
private abbrev ρ := (originalCobleDVRSecondAffineRestriction K v h).hom
private abbrev d := originalCobleDVRSecondNativeCentreRestriction K v h
private abbrev j : W K v V ⟶ W K v r.U :=
  (Opens.map (c K v).base).map (homOfLE (show V.val≤r.U.val from h))
private abbrev res (X : J K v r.U) := originalCobleDVRSecondActualConormalRestrictedIdealElement K v h X

private theorem EulerCoefficients_map {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (b : Bool) (i : Fin 2) (a c δ : A) :
    (f (EulerConormalRowCoefficients b i a c δ).1,
     f (EulerConormalRowCoefficients b i a c δ).2) =
      EulerConormalRowCoefficients b i (f a) (f c) (f δ) := by
  cases b <;> fin_cases i <;> simp [EulerConormalRowCoefficients]

theorem original_Coble_DVR_second_actual_Euler_restricted_native_conormal_basis
    (x : Y K v) (hx : x∈V.val)
    (b : Bool) (u : (D K v r.U)ˣ) (a δ : D K v r.U)
    (X : Fin 2 → J K v r.U) (l m : Fin 2 → Vring K v r.U)
    (hX : ∀ i, (X i).val=l i*r.tτ.val+m i*r.tg.val)
    (hCoeff : ∀ i, (q K v r.U (l i),q K v r.U (m i)) =
      EulerConormalRowCoefficients b i (u:D K v r.U) a δ) :
    Function.Bijective (fun p : Γ(G K,W K v V) × Γ(G K,W K v V) =>
      p.1 • (M K v).presheaf.map (j K v r V h).op (z K v r.U (X 0))+
      p.2 • (M K v).presheaf.map (j K v r V h).op (z K v r.U (X 1))) := by
  let s := rV K v r V h x hx
  let ϕ : Vring K v r.U →+* Vring K v V := ρ K v r V h
  let ψ : D K v r.U →+* D K v V := d K v r V h
  let Y' : Fin 2 → J K v V := fun i => res K v r V h (X i)
  let l' : Fin 2 → Vring K v V := fun i => ϕ (l i)
  let m' : Fin 2 → Vring K v V := fun i => ϕ (m i)
  let u' : (D K v V)ˣ := Units.map ψ.toMonoidHom u
  have hY (i : Fin 2) : (Y' i).val=
      l' i*(show Vring K v V from s.tτ.val)+m' i*(show Vring K v V from s.tg.val) := by
    change ϕ (X i).val=ϕ (l i)*ϕ r.tτ.val+ϕ (m i)*ϕ r.tg.val
    exact (congrArg ϕ (hX i)).trans ((map_add ϕ _ _).trans
      (congrArg₂ (·+·) (map_mul ϕ _ _) (map_mul ϕ _ _)))
  have hRead (i : Fin 2) : (q K v V (l' i),q K v V (m' i)) =
      EulerConormalRowCoefficients b i (u':D K v V) (ψ a) (ψ δ) := by
    have h₀ := congrArg (fun p : D K v r.U × D K v r.U => (ψ p.1,ψ p.2)) (hCoeff i)
    have h₁ := EulerCoefficients_map ψ b i (u:D K v r.U) a δ
    exact h₀.trans h₁
  have hBasis := original_Coble_DVR_second_actual_Euler_native_conormal_pair_basis K v
    s b u' (ψ a) (ψ δ) Y' l' m' hY hRead
  have hRes (i : Fin 2) : (M K v).presheaf.map (j K v r V h).op (z K v r.U (X i)) =
      z K v V (Y' i) :=
    original_Coble_DVR_second_actual_native_conormal_class_restrict K v h (X i)
  have hEq : (fun p : Γ(G K,W K v V) × Γ(G K,W K v V) =>
      p.1 • (M K v).presheaf.map (j K v r V h).op (z K v r.U (X 0))+
      p.2 • (M K v).presheaf.map (j K v r V h).op (z K v r.U (X 1))) =
      (fun p : Γ(G K,W K v V) × Γ(G K,W K v V) => p.1 • z K v V (Y' 0)+p.2 • z K v V (Y' 1)) := by
    funext p
    exact congrArg₂ (·+·) (congrArg (p.1 • ·) (hRes 0)) (congrArg (p.2 • ·) (hRes 1))
  exact (congrArg Function.Bijective hEq).mpr hBasis

end EPIPaperISexticProj.E0AlgebraicSpecialization
