import BiranIIOriginalMovingScalarTower
import BiranIIOriginalAffineFactorOpenOrders
import BiranIIOriginalFiniteAffineFactorDivisor
import BiranIIOriginalFiniteSecondMarkedProjectiveFactorial
import EPINativeGaloisScalarFactorMembers
import EPINativeMovingFactorMemberBound
import EPINativeMovingCartierPrimeAvoidance

/-! Complete the actual original signed Galois orbit on the same labelled E-surface by extending to its actual algebraically closed scalar surface, forming one complete originalized native polynomial section basis, and producing the actual integral factor members. The native final estimate follows on the original moving line without assuming the descended divisor effective. -/
namespace BiranII.OriginalNativeAllMovingMemberBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open TauCeti.AlgebraicGeometry SchemeWeilDivisor Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open BiranII.OriginalMovingScalarTower BiranII.OriginalAffineFactorOpen
open BiranII.OriginalAffineFactorOpenOrders
open BiranII.OriginalFiniteSecondMarkedProjectiveFactorial
open BiranII.OriginalFiniteTwoStageRationalFunctionField BiranII.OriginalFiniteAffineFactorDivisor
open EPI.NativeMovingCartierPrimeAvoidance EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 2) k

/-- The scalar action is the actual original marked ground map, not a
fresh arbitrary Over choice. Rigid abbreviation used in both checks. -/
abbrev originalSignedOrbitGroundOver {k : Type u} [Field k] [CharZero k]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ] (S : OriginalSurface k ι ρ) :
    S.X.Over (Spec (CommRingCat.of k)) := ⟨S.ground⟩

abbrev originalSignedOrbitPlaneOver (k : Type u) [Field k] :
    (originalPlane k).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩

attribute [local instance] originalSignedOrbitGroundOver originalSignedOrbitPlaneOver

theorem actual_original_signed_orbit_member_bound
    {k F E L : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Field E] [CharZero E] [Field L] [CharZero L] [IsAlgClosed L]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ]
    (S : OriginalSurface k ι ρ) (S_E : OriginalSurface E ι ρ)
    [IsIntegral S.X] [IsNoetherian S.X] [IsProper S.ground] [S.X.IsProjectiveOver k]
    [IsIntegral S_E.X] [IsLocallyNoetherian S_E.X]
    [∀ x : S.X, UniqueFactorizationMonoid (S.X.presheaf.stalk x)]
    [∀ x : S_E.X, UniqueFactorizationMonoid (S_E.X.presheaf.stalk x)]
    [IsIntegral (originalPlane k)] [IsIntegral (originalPlane E)]
    [IsDominant S.β] [IsDominant S_E.β]
    (a_KE : OriginalScalarBridge S S_E)
    (hdim : topologicalKrullDim S.X ≤ 2)
    (e : S.X.functionField ≃ₐ[k] FractionRing (B k))
        (eE : S_E.X.functionField ≃ₐ[E] FractionRing (B E))
        (hRead : ∀ z : (originalPlane k).functionField, e (S.β.functionFieldMap z) =
          (parameterization k).functionFieldAlgEquivOfIsOpenImmersion
            originalParameterization_overCoefficients (FractionRing (B k)) z)
        (hReadE : ∀ z : (originalPlane E).functionField, eE (S_E.β.functionFieldMap z) =
          (parameterization E).functionFieldAlgEquivOfIsOpenImmersion
            originalParameterization_overCoefficients (FractionRing (B E)) z)
        (D Csign : SchemeWeilDivisor S.X)
        (hUne : Nonempty S.U)
        (hC0 : ∀ z : CodimensionOnePoint S.X, (z : S.X) ∈ S.U →
          WeilDivisor.coeff Csign z = 0)
        (hPrimeC : ∀ f : B k, Irreducible f → ∃ z : CodimensionOnePoint S.X,
          S.X.ord (e.symm (algebraMap (B k) (FractionRing (B k)) f)) z = 1 ∧
          (∀ a : B k, ¬ f ∣ a → S.X.ord (e.symm (algebraMap (B k) (FractionRing (B k)) a)) z = 0) ∧
          WeilDivisor.coeff Csign z = 0)
        (w : B E) (Tfac : Finset (B E)) (hTfac : Tfac.Nonempty)
        (hOrbit : ∀ q, q ∈ Tfac ↔ ∃ σ : E ≃ₐ[F] E, MvPolynomial.map σ.toAlgHom.toRingHom w = q)
        (hCoeffE : ∀ (η : CodimensionOnePoint S.X) (ξ : CodimensionOnePoint S_E.X),
          a_KE.surfaceProj (ξ : S_E.X) = (η : S.X) →
          WeilDivisor.coeff Csign η =
            -S_E.X.ord (eE.symm (algebraMap (B E) (FractionRing (B E)) w)) (ξ : S_E.X))
        (hAbs : ∀ q ∈ Tfac, Irreducible (MvPolynomial.map (algebraMap E L) q))
        (hPowerD : weilToLineBundleClassHom S.X D =
          (Tfac.card : ℤ) • weilToLineBundleClassHom S.X Csign)
        (n : ℕ) (c' : Fin (n+1) → B k) (hInd' : LinearIndependent k c')
        (t : Fin n → L) (ht : AlgebraicIndependent k t)
        (hProd : Associated
          (MvPolynomial.map (algebraMap k L) (c' 0) + ∑ i : Fin n,
            MvPolynomial.C (t i) * MvPolynomial.map (algebraMap k L) (c' i.succ))
          (∏ q ∈ Tfac, MvPolynomial.map (algebraMap E L) q))
    (hDim : Module.finrank k Γ((actualMovingLine D).obj,⊤) = n+1)
    (hSquare : 0 ≤ classIntersectionNumber k S.X (mk (actualMovingLine D)) (mk (actualMovingLine D)))
    (hLinear : eulerCharLinearForm k hdim (Additive.ofMul (mk (actualMovingLine D))) < 0) :
    let A := actualMovingLine D
    (Module.finrank k Γ(A.obj,⊤) : ℝ) ≤ 1 + max
        (Real.sqrt (classIntersectionNumber k S.X (mk A) (mk A) : ℝ) +
          (classIntersectionNumber k S.X (mk A) (mk A) : ℝ)/2)
        (-(eulerCharLinearForm k hdim (Additive.ofMul (mk A)) : ℝ)/2) := by
  classical
  intro A
  let _ : Nonempty S.U := hUne
  let _ : Nonempty (⊤ : S.X.Opens) := ⟨⟨genericPoint S.X,by simp⟩⟩
  let D₀ := equivCartierDivisorOfUniqueFactorizationMonoid D
  obtain ⟨S_L,a_L,_,_,_,_,_⟩ := actual_original_moving_scalar_step (L:=L) S_E
  let a_KEL := a_KE.comp a_L
  let _ : (originalPlane L).Over (Spec (CommRingCat.of L)) := ⟨Proj.toSpecCoeff (grade L)⟩
  let _ : S_L.X.Over (Spec (CommRingCat.of L)) := ⟨S_L.ground⟩
  have geomL := actual_original_finite_second_marked_projective_factorial
    S_L.p S_L.hp S_L.q S_L.hq S_L.hDistinct
  let _ : IsIntegral S_L.X := geomL.1
  let _ : IsProper S_L.ground := geomL.2.1
  let _ : IsNoetherian S_L.X := isNoetherian_of_finiteType S_L.ground
  let _ : ∀ x : S_L.X, UniqueFactorizationMonoid (S_L.X.presheaf.stalk x) := geomL.2.2.2.2.1
  let _ : S_L.X.IsProjectiveOver L := geomL.2.2.2.1
  have hdimL : topologicalKrullDim S_L.X ≤ 2 := geomL.2.2.2.2.2.le
  let _ : Nonempty (⊤ : S_L.X.Opens) := ⟨⟨genericPoint S_L.X,by simp⟩⟩
  obtain ⟨hPL,_,hDomL,eL,hReadL,hAffRaw⟩ :=
    actual_original_twice_marked_affine_factor_divisor S_L.p S_L.hp S_L.q S_L.hq S_L.hDistinct
  let _ : IsIntegral (originalPlane L) := hPL
  let _ : IsDominant S_L.β := hDomL
  obtain ⟨pL,hPL',hInj,hRange,_,_,hClass,_,_,_,cBase,_,_,_,_,hSpan⟩ :=
    EPI.NativeScalarBoundaryPolynomialBasis.actual_native_scalar_boundary_polynomial_basis
      a_KEL.planeProj a_KEL.surfaceProj a_KEL.surfaceCartesian S.β S_L.β a_KEL.betaComm
      (parameterization k) (parameterization L) originalParameterization_overCoefficients
      originalParameterization_overCoefficients a_KEL.affineComm e eL hRead hReadL Csign hPrimeC
  obtain ⟨_,hAffineL⟩ :=
    actual_original_fixed_affine_factor_nonempty_open_orders L S_L.I S_L.J eL hAffRaw
  have hOpenRead (x : S_L.X) : x ∈ S_L.U ↔ a_KEL.surfaceProj x ∈ S.U :=
    iff_of_eq (congrArg (fun V : S_L.X.Opens => x ∈ V) a_KEL.openPullback)
  have hAffine (q : B L) (hq : Irreducible q) :
      ∃ z : CodimensionOnePoint S_L.X, a_KEL.surfaceProj (z : S_L.X) ∈ S.U ∧
        S_L.X.ord (eL.symm (algebraMap (B L) (FractionRing (B L)) q)) (z : S_L.X) = 1 ∧
        ∀ ζ : CodimensionOnePoint S_L.X, a_KEL.surfaceProj (ζ : S_L.X) ∈ S.U →
          ζ ≠ z → S_L.X.ord (eL.symm (algebraMap (B L) (FractionRing (B L)) q)) (ζ : S_L.X) = 0 := by
    obtain ⟨_,z,_,hz,_,hOrd,_,hOther⟩ := hAffineL q hq
    exact ⟨z,(hOpenRead (z : S_L.X)).mp hz,hOrd,fun ζ hζ hNe =>
      hOther ζ ((hOpenRead (ζ : S_L.X)).mpr hζ) hNe⟩
  have hMembers := EPI.NativeGaloisScalarFactorMembers.actual_native_galois_scalar_factor_members
    a_KE.surfaceProj a_KEL.surfaceProj a_L.surfaceProj a_KE.surfaceCartesian
    a_KEL.surfaceCartesian a_L.surfaceCartesian rfl
    a_KE.planeProj a_L.planeProj a_KE.planeCartesian S.β S_E.β S_L.β
    a_KE.betaComm a_L.betaComm S_E.beta_ground (parameterization k)
    (parameterization E) (parameterization L) originalParameterization_overCoefficients
    originalParameterization_overCoefficients a_KE.affineComm a_L.affineComm
    eE eL hReadE hReadL pL hPL' hInj hRange S.U Csign hC0 w Tfac hOrbit hCoeffE
    hAbs hAffine cBase hSpan
  let C := actualMovingLine Csign
  have hAClass : weilToLineBundleClassHom S.X D = Additive.ofMul (mk A) := by
    have h := weilToLineBundleClassHom_toWeilDivisor D₀
    have hD₀ : D₀.toWeilDivisor = D := toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid D
    rw [hD₀] at h
    exact h
  have hCClass : weilToLineBundleClassHom S.X Csign = Additive.ofMul (mk C) := by
    have h := weilToLineBundleClassHom_toWeilDivisor (equivCartierDivisorOfUniqueFactorizationMonoid Csign)
    rw [toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid] at h
    exact h
  have hPower : Additive.ofMul (mk A) = (Tfac.card : ℤ) • Additive.ofMul (mk C) := by
    rw [← hAClass,← hCClass]
    exact hPowerD
  have hFinalMembers (q : B E) (hq : q ∈ Tfac) :
      ∃ z : CodimensionOnePoint S_L.X,
        LineBundleClass.pullback a_KEL.surfaceProj (mk C) = primeDivisorClass z ∧
        ∃ d : Fin (Module.finrank k Γ(C.obj,⊤)) → L, MvPolynomial.map (algebraMap E L) q =
          ∑ i, d i • MvPolynomial.map (algebraMap k L) (cBase i) := by
    obtain ⟨z,_,_,_,hz,d,hd⟩ := hMembers q hq
    have hCmul : (weilToLineBundleClassHom S.X Csign).toMul = mk C :=
      congrArg Additive.toMul hCClass
    refine ⟨z,?_,d,hd⟩
    rw [← hCmul,hClass]
    exact congrArg Additive.toMul hz
  exact EPI.NativeMovingFactorMemberBound.actual_native_moving_factor_member_bound
    a_KEL.surfaceProj a_KEL.surfaceCartesian hdim hdimL A C hDim c' hInd' t ht cBase Tfac hTfac
    hAbs hProd hPower hSquare hLinear hFinalMembers

end
end BiranII.OriginalNativeAllMovingMemberBound
