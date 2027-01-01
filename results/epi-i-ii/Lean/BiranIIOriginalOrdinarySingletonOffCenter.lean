import BiranIIOriginalMovingDirectionGlobalWeightedLine
import BiranIINativeGlobalSelectedDirectionSectionRank
import EPIPaperIOriginalX0MarkedPointNativeReadback
import EPI.PolynomialJet

/-! An ordinary moving singleton, not an infinitely-near point.
The virtual radial/slope coordinates only give an affine coordinate
isomorphism. Its new chart map lands in the original plane away from
every actual proper center, and evaluates at the literal point (a,t).
All proper exceptional weights pull back to the unit ideal. -/
namespace BiranII.OriginalOrdinarySingletonOffCenter
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev ordinarySingletonSeparator {ι : Type w} [Fintype ι] (p : ι → k × k) : R k :=
  ∏ j, markedGenerator (p j) 0

abbrev ordinarySingletonRing {ι : Type w} [Fintype ι] (p : ι → k × k) (a : k) :=
  NativeRankChartRing (a,0) 0 (ordinarySingletonSeparator p)

def ordinarySingletonCoordinateEquiv (a : k) : R k ≃+* NativeChart (a,0) 0 :=
  (EPI.PolynomialJet.shift (a,0)).toRingEquiv.trans
    (EPI.Incidence.Coble.PlaneBlowup.polynomialChart (a,0) 0)

abbrev ordinarySingletonCoeff {ι : Type w} [Fintype ι] (p : ι → k × k) (a : k) :
    R k →+* ordinarySingletonRing p a :=
  (localizedDirectionCoefficient (a,0) 0
    (nativeCoeff (a,0) 0 (ordinarySingletonSeparator p))).comp
      (ordinarySingletonCoordinateEquiv a).toRingHom

private theorem original_ordinary_coordinate_C (a c : k) :
    nativeCoeff (a,0) 0 (MvPolynomial.C c) =
      ordinarySingletonCoordinateEquiv a (MvPolynomial.C c) := by
  let E : R k ≃+* NativeChart (a,0) 0 :=
    EPI.Incidence.Coble.PlaneBlowup.polynomialChart (a,0) 0
  apply E.symm.injective
  calc
    _ = blow (a,0) 0 (MvPolynomial.C c) := original_map (a,0) 0 _
    _ = MvPolynomial.C c := blow_C (a,0) 0 c
    _ = E.symm (ordinarySingletonCoordinateEquiv a (MvPolynomial.C c)) := by
      change _ = E.symm (E ((EPI.PolynomialJet.shift (a,0)) (MvPolynomial.C c)))
      rw [RingEquiv.symm_apply_apply,EPI.PolynomialJet.shift_C]

private theorem original_ordinary_coordinate_X0 (a : k) :
    nativeCoeff (a,0) 0 (MvPolynomial.X (0 : Fin 2)) =
      ordinarySingletonCoordinateEquiv a (MvPolynomial.X (0 : Fin 2)) := by
  let E : R k ≃+* NativeChart (a,0) 0 :=
    EPI.Incidence.Coble.PlaneBlowup.polynomialChart (a,0) 0
  apply E.symm.injective
  calc
    _ = blow (a,0) 0 (MvPolynomial.X (0 : Fin 2)) := original_map (a,0) 0 _
    _ = (MvPolynomial.X (0 : Fin 2) : R k) + MvPolynomial.C a := by
      rw [blow_X,ray_eq,mul_one,show markCoordinate (a,0) (0 : Fin 2) = a from rfl]
    _ = E.symm (ordinarySingletonCoordinateEquiv a (MvPolynomial.X (0 : Fin 2))) := by
      change _ = E.symm (E ((EPI.PolynomialJet.shift (a,0)) (MvPolynomial.X (0 : Fin 2))))
      rw [RingEquiv.symm_apply_apply,EPI.PolynomialJet.shift_X,
        show markCoordinate (a,0) (0 : Fin 2) = a from rfl]

private theorem original_ordinary_separator_readback {ι : Type w} [Fintype ι]
    (p : ι → k × k) (a : k) :
    nativeCoeff (a,0) 0 (ordinarySingletonSeparator p) =
      ordinarySingletonCoordinateEquiv a (ordinarySingletonSeparator p) := by
  change nativeCoeff (a,0) 0 (∏ j, markedGenerator (p j) 0) =
    ordinarySingletonCoordinateEquiv a (∏ j, markedGenerator (p j) 0)
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  change nativeCoeff (a,0) 0 (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (p j).1) =
    ordinarySingletonCoordinateEquiv a (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (p j).1)
  rw [map_sub,map_sub,original_ordinary_coordinate_X0,original_ordinary_coordinate_C]

theorem actual_original_ordinary_singleton_separator
    {ι : Type w} [Fintype ι] [Infinite k] (p : ι → k × k) :
    ∃ a : k, (∀ j, a ≠ (p j).1) ∧
      MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ := (Set.finite_range (fun j => (p j).1)).exists_notMem
  have h (j : ι) : a ≠ (p j).1 := fun he => ha ⟨j,he.symm⟩
  refine ⟨a,h,?_⟩
  change MvPolynomial.eval (markCoordinate (a,0)) (∏ j, markedGenerator (p j) 0) ≠ 0
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  change MvPolynomial.eval (markCoordinate (a,0))
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (p j).1) ≠ 0
  rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C]
  exact sub_ne_zero.mpr (h j)

theorem actual_original_ordinary_singleton_weight_maps_top
    {ι : Type w} [Fintype ι] (p : ι → k × k) (a : k) (n : ι → ℕ) :
    (∏ j, markedIdeal (p j)^n j).map (ordinarySingletonCoeff p a) = ⊤ := by
  classical
  let r := ordinarySingletonCoeff p a
  let s := ordinarySingletonSeparator p
  let c := localizedDirectionCoefficient (a,0) 0 (nativeCoeff (a,0) 0 s)
  have hr : r s = c (nativeCoeff (a,0) 0 s) :=
    congrArg c (original_ordinary_separator_readback p a).symm
  have hU : IsUnit (r s) := by
    rw [hr]
    exact IsLocalization.Away.algebraMap_isUnit (S := ordinarySingletonRing p a) (nativeCoeff (a,0) 0 s)
  have hEach (j : ι) : (markedIdeal (p j)).map r = ⊤ := by
    have hdiv : markedGenerator (p j) 0 ∣ s :=
      Finset.dvd_prod_of_mem (fun j => markedGenerator (p j) 0) (Finset.mem_univ j)
    have hUj : IsUnit (r (markedGenerator (p j) 0)) :=
      isUnit_of_dvd_unit (map_dvd r hdiv) hU
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem r (markedGenerator_mem (p j) 0)) hUj
  change (∏ j, markedIdeal (p j)^n j).map r = ⊤
  calc
    _ = ∏ j, ((markedIdeal (p j)).map r)^n j :=
      (map_prod (Ideal.mapHom r) (fun j => markedIdeal (p j)^n j) Finset.univ).trans
        (Finset.prod_congr rfl (fun j _ => Ideal.map_pow r (markedIdeal (p j)) (n j)))
    _ = ∏ _j : ι, (1 : Ideal (ordinarySingletonRing p a)) :=
      Finset.prod_congr rfl (fun j _ =>
        (congrArg (fun J : Ideal (ordinarySingletonRing p a) => J ^ n j)
          ((hEach j).trans Ideal.one_eq_top.symm)).trans (one_pow _))
    _ = _ := by simp [Ideal.one_eq_top]

theorem actual_original_ordinary_singleton_ground_coeff
    {ι : Type w} [Fintype ι] (p : ι → k × k) (a : k) :
    (ordinarySingletonCoeff p a).comp (MvPolynomial.C : k →+* R k) =
      nativeRankChartGround (a,0) 0 (ordinarySingletonSeparator p) := by
  apply RingHom.ext
  intro c
  exact congrArg (localizedDirectionCoefficient (a,0) 0
    (nativeCoeff (a,0) 0 (ordinarySingletonSeparator p))) (original_ordinary_coordinate_C a c).symm

theorem actual_original_ordinary_singleton_residue_coeff
    {ι : Type w} [Fintype ι] (p : ι → k × k) (a : k)
    (hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0)
    (t : k) :
    (nativeRankChartResidue (a,0) 0 (ordinarySingletonSeparator p) hs t).comp
      (ordinarySingletonCoeff p a) = MvPolynomial.eval (markCoordinate (a,t)) := by
  let s := ordinarySingletonSeparator p
  let E : R k ≃+* NativeChart (a,0) 0 :=
    EPI.Incidence.Coble.PlaneBlowup.polynomialChart (a,0) 0
  have hRead (f : R k) :
      nativeRankChartResidue (a,0) 0 s hs t (ordinarySingletonCoeff p a f) =
        MvPolynomial.eval (markCoordinate (0,t)) (EPI.PolynomialJet.shift (a,0) f) := by
    calc
      _ = directionEval (a,0) 0 t (ordinarySingletonCoordinateEquiv a f) :=
        actual_localized_direction_eval_on_coefficient (a,0) 0 (nativeCoeff (a,0) 0 s) t
          (actual_direction_base_separator_nonzero (a,0) 0 s hs t) _
      _ = _ := by
        change MvPolynomial.eval (markCoordinate (0,t))
          (E.symm (E (EPI.PolynomialJet.shift (a,0) f))) = _
        rw [RingEquiv.symm_apply_apply]
  apply MvPolynomial.ringHom_ext
  · intro c
    change nativeRankChartResidue (a,0) 0 s hs t
      (ordinarySingletonCoeff p a (MvPolynomial.C c)) = _
    simp only [hRead,EPI.PolynomialJet.shift_C,MvPolynomial.eval_C]
  · intro i
    change nativeRankChartResidue (a,0) 0 s hs t
      (ordinarySingletonCoeff p a (MvPolynomial.X i)) = _
    simp only [hRead,EPI.PolynomialJet.shift_X,map_add,MvPolynomial.eval_X,MvPolynomial.eval_C]
    fin_cases i
    · exact zero_add a
    · exact add_zero t

/-- This is the actual ordinary affine parameterization of the plane:
its pullback of every actual weighted center is the unit ideal.
No ordinary center at the virtual coordinate origin is inserted. -/
def ordinarySingletonPlaneChart {ι : Type w} [Fintype ι] (p : ι → k × k) (a : k) :
    Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶ originalPlane k :=
  Spec.map (CommRingCat.ofHom (ordinarySingletonCoeff p a)) ≫ parameterization k

theorem actual_original_ordinary_singleton_plane_chart_weights_top
    {ι : Type w} [Fintype ι] (p : ι → k × k) (a : k) (n : ι → ℕ) :
    (originalFiniteProjectiveWeight p n).comap (ordinarySingletonPlaneChart p a) = ⊤ := by
  change (originalFiniteProjectiveWeight p n).comap
    (Spec.map (CommRingCat.ofHom (ordinarySingletonCoeff p a)) ≫ parameterization k) = ⊤
  rw [actual_original_finite_projective_weighted_ideal_comap_coeff,
    actual_original_ordinary_singleton_weight_maps_top,Ideal.map_top]
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [ofIdealTop_ideal,Ideal.map_top,ideal_top]
  rfl

end
end BiranII.OriginalOrdinarySingletonOffCenter
