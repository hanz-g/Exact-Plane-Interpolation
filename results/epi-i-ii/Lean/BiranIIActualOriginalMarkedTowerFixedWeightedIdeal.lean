import BiranIIActualOriginalMarkedTotalTransformIdealRoster
import BiranIINativeOfficialOrdinaryMarkedSignedNormalization

/-! II, Lemma 10.2: a fixed actual contracted weighted ideal for every
nonnegative order vector of the original marked tower. Its support
lies among the exact projected marks and its pullback-side Cartier
class is the literal negative total exceptional order. The same
individual total transform ideals are chosen once for all weights. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.NativeOfficialOrdinaryMarkedSignedNormalization
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_marked_tower_fixed_weighted_ideal
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E) :
    let g := originalMarkedTowerDown T
    IsProper g ∧ H = LineBundleClass.pullback g (originalPlaneHyperplaneClass k) ∧
    ∃ (J : Fin n → X.IdealSheafData) (hJ : ∀ i, (J i).IsEffectiveCartier),
      (∀ i, mk (hJ i).toInvertibleSheaf = (E i)⁻¹) ∧
      ∀ a : Fin n → ℕ,
        let Z : X.IdealSheafData := ∏ i, J i ^ a i
        let K : (originalPlane k).IdealSheafData := Z.map g
        ∃ hZ : Z.IsEffectiveCartier,
          mk hZ.toInvertibleSheaf = ∏ i, E i ^ (-(a i : ℤ)) ∧
          ∀ p : originalPlane k, p ∈ (K.support : Set (originalPlane k)) →
            ∃ i : Fin n, p = originalMarkedTowerPlaneMarks T i (⊥ : PrimeSpectrum k) := by
  classical
  intro g
  obtain ⟨_hGround,_hDom,hProper,_hMarks,hH,J,hJ,hClass,hSupport⟩ :=
    actual_original_marked_total_transform_ideal_roster hRoster
  let _ : IsProper g := hProper
  refine ⟨hProper,hH,J,hJ,hClass,?_⟩
  intro a Z K
  have hZ : Z.IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod (s := Finset.univ)
      (fun i _ => TauCeti.isEffectiveCartier_pow (hJ i) (a i))
  refine ⟨hZ,?_,?_⟩
  · have hProd := actual_cartier_product_nat_class J hJ a
    change mk hZ.toInvertibleSheaf = ∏ i, mk (hJ i).toInvertibleSheaf ^ (a i : ℤ) at hProd
    rw [hProd]
    apply Finset.prod_congr rfl
    intro i _
    rw [hClass i,inv_zpow']
  · intro p hp
    change p ∈ (((Z.map g).support) : Set (originalPlane k)) at hp
    rw [support_map,TopologicalSpace.Closeds.coe_closure,
      (g.isClosedMap _ Z.support.isClosed).closure_eq] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    change x ∈ ((∏ i, J i ^ a i).support : Set X) at hx
    rw [coe_support_prod] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have hxi : x ∈ ((J i).support : Set X) := by
      by_cases ha : a i = 0
      · simp [ha,one_eq_top,support_top] at hi
      · rwa [support_pow _ _ ha] at hi
    exact ⟨i,hSupport i x hxi⟩

end
end BiranII.JointOrdinary
