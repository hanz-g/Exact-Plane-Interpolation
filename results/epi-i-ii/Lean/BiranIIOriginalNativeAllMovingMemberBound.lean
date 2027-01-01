import BiranIINativeMovingRigidSignedOrbitCore
import BiranIIOriginalMovingRigidScalarCoordinateStep
import BiranIIOriginalSignedOrbitMemberBound

/-! Exact original moving-member estimate of Paper II §11.3 (11.5).
The same actual original twice-marked plane, complete primitive basis,
normalized reindexing, actual scalar labelled surfaces and signed
divisor quotient feed the original native late bound. No imported held
A-heavy signed witness or substitute model. -/
namespace BiranII.OriginalNativeAllMovingMemberBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open TauCeti.AlgebraicGeometry SchemeWeilDivisor Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open BiranII.OriginalMovingScalarTower BiranII.OriginalAffineFactorOpen
open BiranII.OriginalAffineFactorOpenOrders BiranII.OriginalFiniteMovingPrimitiveBoundary
open BiranII.OriginalFiniteSecondMarkedProjectiveFactorial
open BiranII.OriginalFiniteTwoStageRationalFunctionField
open EPI.NativeMovingCartierPrimeAvoidance EPI.NativeCartierRationalSectionBasis
open BiranII.OriginalMovingRigidCoordinateCore BiranII.OriginalMovingRigidScalarCoordinateStep
open BiranII.OriginalMovingPrimitiveBasisCore BiranII.OriginalMovingNormalizedOrbitCore
open BiranII.NativeMovingRigidSignedOrbitCore
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion
attribute [local instance 2100] nativeFractionAlgebra nativeFractionSMul
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 2) k
private abbrev K (k : Type u) [Field k] (n : ℕ) := FractionRing (MvPolynomial (Fin n) k)

theorem actual_original_native_all_moving_member_bound
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ] (S : OriginalSurface k ι ρ) :
    let _ : S.X.Over (Spec (CommRingCat.of k)) := ⟨S.ground⟩
    let geom := actual_original_finite_second_marked_projective_factorial S.p S.hp S.q S.hq S.hDistinct
    let _ : IsIntegral S.X := geom.1
    let _ : IsProper S.ground := geom.2.1
    let _ : IsNoetherian S.X := isNoetherian_of_finiteType S.ground
    let _ : S.X.IsProjectiveOver k := geom.2.2.2.1
    let _ : ∀ x : S.X, UniqueFactorizationMonoid (S.X.presheaf.stalk x) := geom.2.2.2.2.1
    let hdim : topologicalKrullDim S.X ≤ 2 := geom.2.2.2.2.2.le
    ∀ D : SchemeWeilDivisor S.X,
      let A := actualMovingLine D
      ∀ (_hMove : ∀ η : CodimensionOnePoint S.X, ∃ a : Additive S.X.functionFieldˣ,
          0 ≤ D + (WeilDivisor.OrderSystem.ofScheme S.X).principalDivisor a ∧
          (D + (WeilDivisor.OrderSystem.ofScheme S.X).principalDivisor a) η = 0)
        (_hSquare : 0 ≤ classIntersectionNumber k S.X (mk A) (mk A))
        (_hLinear : eulerCharLinearForm k hdim (Additive.ofMul (mk A)) < 0),
      (Module.finrank k Γ(A.obj,⊤) : ℝ) ≤ 1 + max
        (Real.sqrt (classIntersectionNumber k S.X (mk A) (mk A) : ℝ) +
          (classIntersectionNumber k S.X (mk A) (mk A) : ℝ)/2)
        (-(eulerCharLinearForm k hdim (Additive.ofMul (mk A)) : ℝ)/2) := by
  classical
  intro ov geom intX properX noethX projX factX hdim D A hMove hSquare hLinear
  let _ : S.X.Over (Spec (CommRingCat.of k)) := ov
  let _ : IsIntegral S.X := intX
  let _ : IsProper S.ground := properX
  let _ : IsNoetherian S.X := noethX
  let _ : S.X.IsProjectiveOver k := projX
  let _ : ∀ x : S.X, UniqueFactorizationMonoid (S.X.presheaf.stalk x) := factX
  let _ : Nonempty (⊤ : S.X.Opens) := ⟨⟨genericPoint S.X,by simp⟩⟩
  let _ : (originalPlane k).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
  let H₀ := Module.finrank k Γ(A.obj,⊤)
  by_cases hs : H₀ ≤ 1
  · have hH : (Module.finrank k Γ(A.obj,⊤) : ℝ) ≤ 1 := by exact_mod_cast hs
    have hK : (0 : ℝ) ≤ -(eulerCharLinearForm k hdim (Additive.ofMul (mk A)) : ℝ)/2 := by
      have h : (eulerCharLinearForm k hdim (Additive.ofMul (mk A)) : ℝ) ≤ 0 := by
        exact_mod_cast hLinear.le
      linarith
    exact hH.trans (le_add_of_nonneg_right (hK.trans (le_max_right _ _)))
  let n := H₀-1
  have hn : 0 < n := by dsimp [n]; omega
  have hDim : Module.finrank k Γ(A.obj,⊤) = n+1 := by change H₀ = n+1; dsimp [n]; omega
  obtain ⟨P⟩ := actual_original_moving_primitive_basis_data S D n hMove hDim
  obtain ⟨R⟩ := actual_native_normalized_orbit_data P hn
  let K₀ := K k n
  let E := (R.E : Type u)
  let L := AlgebraicClosure K₀
  obtain ⟨S_K,a_K,_,_,_,_,_,⟨CK⟩⟩ :=
    actual_original_rigid_scalar_coordinate_step (L:=K₀) S
  obtain ⟨S_E,a_E,_,_,_,_,_,⟨CE⟩⟩ :=
    actual_original_rigid_scalar_coordinate_step (L:=E) S_K
  let a_KE := a_K.comp a_E
  let _ : (originalPlane E).Over (Spec (CommRingCat.of E)) := ⟨Proj.toSpecCoeff (grade E)⟩
  let _ : S_E.X.Over (Spec (CommRingCat.of E)) := ⟨S_E.ground⟩
  let _ : IsIntegral S_E.X := CE.surfaceIntegral
  let _ : IsNoetherian S_E.X := CE.noetherian
  let _ : ∀ x : S_E.X, UniqueFactorizationMonoid (S_E.X.presheaf.stalk x) := CE.factorial
  let _ : IsIntegral (originalPlane k) := P.coordinates.planeIntegral
  let _ : IsIntegral (originalPlane E) := CE.planeIntegral
  let _ : IsDominant S.β := P.coordinates.dominant
  let _ : IsDominant S_E.β := CE.dominant
  obtain ⟨Csign,_,_,hCoeffE,hPowerD,hC0,hPrimeC⟩ :=
    actual_native_rigid_signed_orbit D P R a_K a_E CK CE S_E.beta_ground hMove
  let tK (i : Fin n) := algebraMap (MvPolynomial (Fin n) k) K₀ (MvPolynomial.X i)
  let t (i : Fin n) := algebraMap K₀ L (tK i)
  have htK : AlgebraicIndependent k tK :=
    (MvPolynomial.algebraicIndependent_X (Fin n) k).map'
      (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) K₀)
      (IsFractionRing.injective (MvPolynomial (Fin n) k) K₀)
  have ht : AlgebraicIndependent k t :=
    htK.map' (f := IsScalarTower.toAlgHom k K₀ L) (algebraMap K₀ L).injective
  let G : B K₀ := MvPolynomial.map (algebraMap k K₀) (R.c 0) +
    ∑ i : Fin n, MvPolynomial.C
      (algebraMap (MvPolynomial (Fin n) k) K₀ (MvPolynomial.X i)) *
        MvPolynomial.map (algebraMap k K₀) (R.c i.succ)
  have hGmap : MvPolynomial.map (algebraMap K₀ L) G =
      MvPolynomial.map (algebraMap k L) (R.c 0) + ∑ i : Fin n,
        MvPolynomial.C (t i) * MvPolynomial.map (algebraMap k L) (R.c i.succ) := by
    simp only [G,map_add,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_map,
      ← IsScalarTower.algebraMap_eq k K₀ L,t,tK]
  have hProd : Associated
      (MvPolynomial.map (algebraMap k L) (R.c 0) + ∑ i : Fin n,
        MvPolynomial.C (t i) * MvPolynomial.map (algebraMap k L) (R.c i.succ))
      (∏ q ∈ R.factors, MvPolynomial.map (algebraMap E L) q) := by
    rw [← hGmap]
    exact R.productL
  let e : S.X.functionField ≃ₐ[k] FractionRing (B k) := P.coordinates.e
  let eE : S_E.X.functionField ≃ₐ[E] FractionRing (B E) := CE.e
  exact actual_original_signed_orbit_member_bound (F:=K₀) (E:=E) (L:=L) S S_E a_KE hdim
    e eE P.coordinates.readback CE.readback D Csign P.openNonempty hC0 hPrimeC R.w R.factors
    R.factorNonempty R.orbit hCoeffE (fun q hq => (R.absolute q hq).2.2) hPowerD n R.c
    R.independent t ht hProd hDim hSquare hLinear

end
end BiranII.OriginalNativeAllMovingMemberBound
