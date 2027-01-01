import EPICobleNativeBinaryNegativeTwistLaurent
import EPIActualNativeModuleCommonImage

/-! Native Hom-to-unit vanishing from genuine local generator sections.
Unlike the iso-frame formulation this consumes actual ambient
generator sections after closed pullback (where their values in
the ambient structure ring may be zero). -/
noncomputable section
namespace EPI.ActualNativeTwoPolynomialGeneratorHomNegative
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace EPIPaperI.CobleSecondBlowupChart
open Scheme.Modules EPI.CobleNativeBinaryNegativeTwistLaurent
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
variable {K : Type u} [CommRing K] {X : Scheme.{u}}
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A := standardBinaryLaurentRing K
private abbrev T (U : Fin 2 → X.Opens) := U 0 ⊓ U 1
private abbrev L (U : Fin 2 → X.Opens) : T U ⟶ U 0 := homOfLE inf_le_left
private abbrev R (U : Fin 2 → X.Opens) : T U ⟶ U 1 := homOfLE inf_le_right

theorem actual_native_two_polynomial_generator_powers_Hom_zero_to_unit
    (M : X.Modules) (U : Fin 2 → X.Opens) (hCover : (⊤ : X.Opens) ≤ ⨆ i, U i)
    (b : ∀ i : Fin 2, Γ(M,U i))
    (hBasis : ∀ (i : Fin 2) (V : X.Opens) (hV : V ≤ U i),
      Function.Surjective (fun c : Γ(X,V) => c • M.presheaf.map (homOfLE hV).op (b i)))
    (e : ∀ i : Fin 2, Γ(X,U i) ≃+* Polynomial K) (eT : Γ(X,T U) ≃+* A (K := K))
    (hL : ∀ c : Γ(X,U 0), eT (X.presheaf.map (L U).op c) =
      algebraMap (Polynomial K) (A (K := K)) (e 0 c))
    (hR : ∀ c : Γ(X,U 1), eT (X.presheaf.map (R U).op c) = standardBinaryLaurentReverse K (e 1 c))
    (z : Γ(X,T U)) (r : ℕ) (hr : 0 < r)
    (hz : eT z = (algebraMap (Polynomial K) (A (K := K)) Polynomial.X)^r)
    (hTransition : M.presheaf.map (R U).op (b 1) = z • M.presheaf.map (L U).op (b 0))
    (m : M ⟶ O X) : m = 0 := by
  let c (i : Fin 2) : Γ(X,U i) := m.app (U i) (b i)
  have hEq : X.presheaf.map (R U).op (c 1) =
      z * X.presheaf.map (L U).op (c 0) := by
    change (O X).presheaf.map (R U).op (m.app (U 1) (b 1)) = _
    exact (ConcreteCategory.congr_hom (m.mapPresheaf.naturality (R U).op) (b 1)).symm.trans
      ((congrArg (m.app (T U)).hom hTransition).trans
        ((m.app_smul z (M.presheaf.map (L U).op (b 0))).trans
          (congrArg (fun v : Γ(X,T U) => z*v)
            (ConcreteCategory.congr_hom (m.mapPresheaf.naturality (L U).op) (b 0)))))
  let a : Polynomial K →+* A (K := K) := algebraMap _ _
  let x : A (K := K) := a Polynomial.X
  let y : A (K := K) := IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)
  have hc : standardBinaryLaurentReverse K (e 1 (c 1)) = x^r * a (e 0 (c 0)) :=
    (hR (c 1)).symm.trans ((congrArg eT hEq).trans
      ((eT.map_mul _ _).trans (congrArg₂ (· * ·) hz (hL (c 0)))))
  have hxy : x^r*y^r = 1 := by
    rw [← mul_pow]
    exact (congrArg (fun t : A (K := K) => t^r)
      (IsLocalization.Away.mul_invSelf (S := A (K := K)) (Polynomial.X : Polynomial K))).trans (one_pow _)
  have hNeg : a (e 0 (c 0)) = standardBinaryLaurentReverse K (e 1 (c 1)) * y^r := by
    rw [hc]
    calc
      _ = a (e 0 (c 0)) * 1 := (mul_one _).symm
      _ = a (e 0 (c 0)) * (x^r*y^r) := congrArg (fun t => a (e 0 (c 0))*t) hxy.symm
      _ = (x^r*a (e 0 (c 0)))*y^r := by ring
  obtain ⟨h₀,h₁⟩ := native_binary_compatible_negative_twist_polynomials_zero K _ _ r hr hNeg
  have hc₀ : c 0 = 0 := (e 0).injective (h₀.trans (map_zero (e 0)).symm)
  have hc₁ : c 1 = 0 := (e 1).injective (h₁.trans (map_zero (e 1)).symm)
  have hcZ (i : Fin 2) : c i = 0 := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact hc₀
    · exact hc₁
  refine Scheme.Modules.hom_ext m 0 fun V => ?_
  ext s
  rw [Scheme.Modules.Hom.zero_app]
  change m.app V s = 0
  let W (i : Fin 2) := V ⊓ U i
  let j (i : Fin 2) : W i ⟶ V := homOfLE inf_le_left
  let k (i : Fin 2) : W i ⟶ U i := homOfLE inf_le_right
  have hCov : V ≤ ⨆ i, W i := by
    intro q hq
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hCover (Opens.mem_top q))
    exact Opens.mem_iSup.mpr ⟨i,Opens.mem_inf.mpr ⟨hq,hi⟩⟩
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨(O X).presheaf,(O X).isSheaf⟩
  refine F.eq_of_locally_eq' W V j hCov (m.app V s) 0 fun i => ?_
  obtain ⟨t,ht⟩ := hBasis i (W i) inf_le_right (M.presheaf.map (j i).op s)
  have hB : m.app (W i) (M.presheaf.map (k i).op (b i)) = 0 :=
    (ConcreteCategory.congr_hom (m.mapPresheaf.naturality (k i).op) (b i)).trans
      ((congrArg ((O X).presheaf.map (k i).op).hom (hcZ i)).trans (map_zero _))
  exact (ConcreteCategory.congr_hom (m.mapPresheaf.naturality (j i).op) s).symm.trans
    ((congrArg (m.app (W i)).hom ht.symm).trans
      ((m.app_smul t (M.presheaf.map (k i).op (b i))).trans
        ((congrArg (fun w : Γ(O X,W i) => t • w) hB).trans ((smul_zero _).trans (map_zero _).symm))))

end EPI.ActualNativeTwoPolynomialGeneratorHomNegative
