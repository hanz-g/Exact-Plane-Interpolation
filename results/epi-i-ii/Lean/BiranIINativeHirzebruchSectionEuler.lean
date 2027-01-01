import BiranIINativeHirzebruchFibreEuler
import BiranIINativeHirzebruchProjectivity
import BiranIINativeHirzebruchCartierSection
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.EulerCharacteristic

/-! The genuine original section and fibre on the actual F_h.
The section divisor is the inverse of its actual kernel ideal.
Its intersection with the actual fibre is one, and its negative
twist has Euler characteristic zero. The fibre has square zero.
The printed self-intersection S²=-h is NOT imposed here. -/
namespace BiranII.NativeHirzebruchSectionEuler
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeHirzebruchProjectivity BiranII.NativeHirzebruchCartierSection
open BiranII.NativeHirzebruchFibreEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeHirzebruchSectionClass (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k)) :
    LineBundleClass (nativeHirzebruchSurface k h) :=
  (LineBundleClass.mk (actual_native_hirzebruch_section_cartier k h s hs).2.1.toInvertibleSheaf)⁻¹

theorem actual_native_hirzebruch_section_fibre_euler
    (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k)) :
    let X := nativeHirzebruchSurface k h
    let _ : X.Over (Spec (.of k)) :=
      ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    let S := nativeHirzebruchSectionClass k h s hs
    let F := nativeHirzebruchFibreClass k h
    Chow.classIntersectionNumber k X S F = 1 ∧
      Chow.classIntersectionNumber k X F F = 0 ∧
      LineBundleClass.eulerCharBelow k S⁻¹ 3 = 0 := by
  let P := projectiveLine k
  let X := nativeHirzebruchSurface k h
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  let _ : X.Over (Spec (.of k)) := ⟨π ≫ p⟩
  let _ : X.IsProjectiveOver k := actual_native_hirzebruch_projective k h
  let _ : IsProper (X ↘ Spec (.of k)) :=
    (actual_native_hirzebruch_smooth_proper_ruling k h).2.2.2
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  have hGeom := actual_native_hirzebruch_factorial_dimension k h
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hGeom.1
  have hDim : topologicalKrullDim X ≤ 2 := hGeom.2.le
  have hCart := actual_native_hirzebruch_section_cartier k h s hs
  let _ : IsClosedImmersion s := hCart.1
  let I := s.ker
  let hI : I.IsEffectiveCartier := hCart.2.1
  let t : I.subscheme ⟶ P := I.subschemeι ≫ π
  let _ : IsIso t := hCart.2.2
  let _ : t.IsOver (Spec (.of k)) := ⟨Category.assoc I.subschemeι π p⟩
  let _ : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  let S := nativeHirzebruchSectionClass k h s hs
  let F := nativeHirzebruchFibreClass k h
  have hS : S = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := rfl
  have hsπ : s ≫ π = 𝟙 P := hs
  have hOver : (P ↘ Spec (.of k)) = s ≫ (X ↘ Spec (.of k)) := by
    change p = s ≫ (π ≫ p)
    rw [← Category.assoc,hsπ,Category.id_comp]
  have hDimP : topologicalKrullDim P = 1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one k
  have hDimI : topologicalKrullDim I.subscheme < (2 : ℕ) :=
    ((t.homeomorph.isHomeomorph.topologicalKrullDim_eq).trans hDimP).trans_lt (by decide)
  have hSDeg : LineBundleClass.intersectionNumber k s F = 1 := by
    rw [LineBundleClass.intersectionNumber_def]
    change LineBundleClass.eulerDegree k
      (LineBundleClass.pullback s (LineBundleClass.pullback π (projectiveLine.twistingSheafClass k 1))) = 1
    rw [LineBundleClass.pullback_comp,hsπ,LineBundleClass.pullback_id]
    exact projectiveLine.eulerDegree_twistingSheafClass k 1
  have hSF : Chow.classIntersectionNumber k X S F = 1 := by
    rw [hS]
    exact (Chow.classIntersectionNumber_inv_mk_ker k s hOver hI hDimP.le F).trans hSDeg
  have hχ0 := (actual_native_hirzebruch_fibre_euler_and_higher k h 0).2.1
  change LineBundleClass.eulerCharBelow k (F ^ (0:ℤ)) 3 = 0+1 at hχ0
  rw [zpow_zero] at hχ0
  have hχ1 := (actual_native_hirzebruch_fibre_euler_and_higher k h 1).2.1
  change LineBundleClass.eulerCharBelow k (F ^ (1:ℤ)) 3 = 1+1 at hχ1
  rw [zpow_one] at hχ1
  have hχ2 := (actual_native_hirzebruch_fibre_euler_and_higher k h 2).2.1
  change LineBundleClass.eulerCharBelow k (F ^ (2:ℤ)) 3 = 2+1 at hχ2
  rw [zpow_two] at hχ2
  have hFF' := Chow.eulerCharBelow_mul k hDim F F
  have hFF : Chow.classIntersectionNumber k X F F = 0 := by omega
  have hPχ : LineBundleClass.eulerCharBelow k (1 : LineBundleClass P) 2 = 1 := by
    rw [LineBundleClass.eulerCharBelow_one,Scheme.Modules.eulerCharBelow_two]
    let _ : Subsingleton (Cohomology (InvertibleSheaf.trivial P).obj 1) :=
      projectiveLine.subsingleton_cohomology_succ_trivial k 0
    have h0 : Module.finrank k (Cohomology (InvertibleSheaf.trivial P).obj 0) = 1 :=
      (projectiveLine.cohomologyZeroTrivialLinearEquiv k).finrank_eq.trans (Module.finrank_self k)
    have h1 : Module.finrank k (Cohomology (InvertibleSheaf.trivial P).obj 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  have htχ : LineBundleClass.eulerCharBelow k (1 : LineBundleClass I.subscheme) 2 = 1 := by
    have h := LineBundleClass.eulerCharBelow_pullback_of_isIso (k := k) t (1 : LineBundleClass P) 2
    rw [LineBundleClass.pullback_one] at h
    exact h.trans hPχ
  have hχS := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hDimI (1 : LineBundleClass X)
  rw [one_mul,LineBundleClass.pullback_one,htχ] at hχS
  change LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 -
    LineBundleClass.eulerCharBelow k (LineBundleClass.mk hI.toInvertibleSheaf) 3 = 1 at hχS
  change LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 = 1 at hχ0
  have hNeg : LineBundleClass.eulerCharBelow k (LineBundleClass.mk hI.toInvertibleSheaf) 3 = 0 := by
    rw [hχ0] at hχS
    omega
  refine ⟨hSF,hFF,?_⟩
  change LineBundleClass.eulerCharBelow k S⁻¹ 3 = 0
  rw [hS, inv_inv]
  exact hNeg

end
end BiranII.NativeHirzebruchSectionEuler
