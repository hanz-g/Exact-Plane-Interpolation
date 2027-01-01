import BiranIINativeHirzebruchTautologicalFibre
import BiranIINativeHirzebruchSplitSectionsDisjoint
import BiranIINativeHirzebruchRootPicard
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.Curves.Degree.Power

/-! The native negative quotient section of the literal F_h has
self-intersection -h, without taking that number as a hypothesis.
The actual tautological T has fibre degree one. Native Picard
generation writes T=S^n F^m; the actual fibre pairing forces n=1.
Restriction to the actual disjoint positive quotient section
gives O(h)=O(m), hence m=h. Restriction to the actual negative
quotient section gives T|S=O, hence S²+h=0. This also proves the
actual integral line class T=S*F^h, not merely a numerical class. -/
namespace BiranII.NativeHirzebruchNegativeSectionSquare
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeHirzebruchProjectivity BiranII.NativeHirzebruchCartierSection
open BiranII.NativeHirzebruchFibreEuler BiranII.NativeHirzebruchSectionEuler
open BiranII.NativeHirzebruchNegativeSection BiranII.NativeHirzebruchPositiveSection
open BiranII.NativeHirzebruchSplitSectionsDisjoint BiranII.NativeHirzebruchTautologicalFibre
open BiranII.NativeHirzebruchRootPicard
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_negative_section_square
    (k : Type u) [Field k] (h : ℕ) :
    let X := nativeHirzebruchSurface k h
    let _ : X.Over (Spec (.of k)) :=
      ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    let s := nativeHirzebruchNegativeSection k h
    let hs := (actual_native_hirzebruch_negative_quotient_section k h).1
    let S := nativeHirzebruchSectionClass k h s hs
    let F := nativeHirzebruchFibreClass k h
    let T := mk (projectiveBundle.twistingSheaf (projectiveLine k) (nativeHirzebruchBundle k h).obj 1)
    T = S * F^(h : ℤ) ∧ classIntersectionNumber k X S S = -(h : ℤ) := by
  classical
  intro X ov s hs S F T
  let _ : X.Over (Spec (.of k)) := ov
  let _ : X.IsProjectiveOver k := actual_native_hirzebruch_projective k h
  let _ : IsProper (X ↘ Spec (.of k)) :=
    (actual_native_hirzebruch_smooth_proper_ruling k h).2.2.2
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    (actual_native_hirzebruch_factorial_dimension k h).1
  have hDim : topologicalKrullDim X ≤ 2 := (actual_native_hirzebruch_factorial_dimension k h).2.le
  let P := projectiveLine k
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  obtain ⟨n,m,hT⟩ := actual_native_hirzebruch_root_picard_generator k h s hs T
  have hFT : classIntersectionNumber k X F T = 1 :=
    actual_native_hirzebruch_tautological_fibre_pairing k h
  have hSF : classIntersectionNumber k X S F = 1 :=
    (actual_native_hirzebruch_section_fibre_euler k h s hs).1
  have hFS : classIntersectionNumber k X F S = 1 :=
    (classIntersectionNumber_comm F S).trans hSF
  have hFF : classIntersectionNumber k X F F = 0 :=
    (actual_native_hirzebruch_section_fibre_euler k h s hs).2.1
  have hn' : (1 : ℤ) = n := by
    calc
      _ = classIntersectionNumber k X F T := hFT.symm
      _ = classIntersectionNumber k X F (S^n * F^m) :=
        congrArg (classIntersectionNumber k X F) hT
      _ = n := by
        rw [classIntersectionNumber_mul_right k hDim,
          classIntersectionNumber_zpow_right k hDim,classIntersectionNumber_zpow_right k hDim,
          hFS,hFF,mul_one,mul_zero,add_zero]
  have hn : n = 1 := hn'.symm
  have hT' : T = S * F^m := by rw [hT,hn,zpow_one]
  let t := nativeHirzebruchPositiveSection k h
  have ht : t ≫ π = 𝟙 P := (actual_native_hirzebruch_positive_quotient_section k h).1
  have htT : LineBundleClass.pullback t T = mk (nativeHirzebruchTwist k h) :=
    (actual_native_hirzebruch_positive_quotient_section k h).2.2
  have htS : LineBundleClass.pullback t S = 1 :=
    actual_native_hirzebruch_positive_restrict_negative k h
  have htF : LineBundleClass.pullback t F = projectiveLine.twistingSheafClass k 1 := by
    change LineBundleClass.pullback t
      (LineBundleClass.pullback π (projectiveLine.twistingSheafClass k 1)) = _
    rw [pullback_comp,ht,pullback_id]
  have hEq : mk (nativeHirzebruchTwist k h) =
      (projectiveLine.twistingSheafClass k 1)^m := by
    calc
      _ = LineBundleClass.pullback t T := htT.symm
      _ = LineBundleClass.pullback t (S * F^m) :=
        congrArg (LineBundleClass.pullback t) hT'
      _ = _ := by rw [pullback_mul,pullback_zpow,htS,htF,one_mul]
  have hDeg : eulerDegree k (mk (nativeHirzebruchTwist k h)) = (h : ℤ) :=
    projectiveLine.eulerDegree_twistingSheafClass k (h : ℤ)
  have hPow : eulerDegree k ((projectiveLine.twistingSheafClass k 1)^m) = m := by
    rw [eulerDegree_zpow_of_isIntegral,projectiveLine.eulerDegree_twistingSheafClass,mul_one]
  have hm : m = (h : ℤ) :=
    hPow.symm.trans ((congrArg (eulerDegree k) hEq).symm.trans hDeg)
  have hFinal : T = S * F^(h : ℤ) := hT'.trans (congrArg (fun m : ℤ => S * F^m) hm)
  let _ : IsClosedImmersion s := (actual_native_hirzebruch_negative_quotient_section k h).2.1
  let hI := (actual_native_hirzebruch_section_cartier k h s hs).2.1
  have hGround : p = s ≫ (X ↘ Spec (.of k)) := by
    change p = s ≫ (π ≫ p)
    rw [← Category.assoc,hs,Category.id_comp]
  have hDimP : topologicalKrullDim P ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have hsT : LineBundleClass.pullback s T = 1 :=
    (actual_native_hirzebruch_negative_quotient_section k h).2.2
  have hDegS : LineBundleClass.intersectionNumber k s T = 0 := by
    rw [LineBundleClass.intersectionNumber_def,hsT,eulerDegree_one]
  have hST : classIntersectionNumber k X S T = 0 := by
    change classIntersectionNumber k X (mk hI.toInvertibleSheaf)⁻¹ T = 0
    exact (classIntersectionNumber_inv_mk_ker k s hGround hI hDimP T).trans hDegS
  have hNum : (0 : ℤ) = classIntersectionNumber k X S S + (h : ℤ) := by
    calc
      _ = classIntersectionNumber k X S T := hST.symm
      _ = classIntersectionNumber k X S (S * F^(h : ℤ)) :=
        congrArg (classIntersectionNumber k X S) hFinal
      _ = _ := by
        rw [classIntersectionNumber_mul_right k hDim,classIntersectionNumber_zpow_right k hDim,
          hSF,mul_one]
  exact ⟨hFinal,by omega⟩

end
end BiranII.NativeHirzebruchNegativeSectionSquare
