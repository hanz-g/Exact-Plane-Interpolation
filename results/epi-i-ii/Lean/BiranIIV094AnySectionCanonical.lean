import BiranIINativeRuledEulerCanonicalStep
import BiranIINativeRuledMarkedTower
import BiranIINativeHirzebruchRootCanonicalClass

/-! II 10.4. The canonical formula for the chosen section, on its own roster. -/
namespace BiranII.V094AnySection
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchRootCanonicalClass
open BiranII.NativeHirzebruchSectionEuler BiranII.NativeHirzebruchFibreEuler
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledMarkedTower
open BiranII.NativeRuledEulerCanonicalStep
open BiranII.NativeHirzebruchIntegralRuling BiranII.NativeHirzebruchProjectivity
open BiranII.NativeHirzebruchCartierSection BiranII.NativeHirzebruchEulerPolynomial
open BiranII.NativeHirzebruchSectionHigher
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem canonical_on_roster
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    (hSS : let _ : (nativeHirzebruchSurface k h).Over (Spec (.of k)) :=
        ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
      Chow.classIntersectionNumber k (nativeHirzebruchSurface k h)
        (nativeHirzebruchSectionClass k h s hs) (nativeHirzebruchSectionClass k h s hs) = -(h:ℤ))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    {T : NativeRuledTower k h X π f r}
    {S F : LineBundleClass X} {E : Fin r → LineBundleClass X}
    (roster : NativeRuledTotalTransformRoster k h s hs T S F E) :
    NativeRuledEulerCanonicalInput k h π S F E := by
  induction roster with
  | base =>
    let Y := nativeHirzebruchSurface k h
    let π₀ := nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))
    let _ : Y.Over (Spec (.of k)) := ⟨π₀⟩
    let S := nativeHirzebruchSectionClass k h s hs
    let F := nativeHirzebruchFibreClass k h
    let E : Fin 0 → LineBundleClass Y := fun i => Fin.elim0 i
    have hG := actual_native_hirzebruch_smooth_proper_ruling k h
    have hI := actual_native_hirzebruch_integral_ruling k h
    refine ⟨?_,hG.2.2.1,?_⟩
    swap
    · simpa only [Fin.prod_univ_zero,mul_one] using
        actual_native_hirzebruch_root_canonical_class k h s hs hSS
    change NativeRuledTotalEulerInput k h π₀ S F E
    unfold NativeRuledTotalEulerInput
    refine ⟨hI.1,hG.2.2.2,hG.2.2.1,actual_native_hirzebruch_projective k h,?_⟩
    intro x y w
    have hEmpty : nativeRuledTotalMarkedClass S F E x y w = S^x * F^y := by
      simp [nativeRuledTotalMarkedClass]
    refine ⟨?_,?_⟩
    · rw [hEmpty]
      simpa using actual_native_hirzebruch_euler_polynomial k h s hs x y hSS
    · intro hx L hL d
      rw [hEmpty] at hL
      have hL' : mk L =
          ((mk (actual_native_hirzebruch_section_cartier k h s hs).2.1.toInvertibleSheaf)⁻¹) ^
            (x.toNat:ℤ) * nativeHirzebruchFibreClass k h ^ y := by
        rw [Int.toNat_of_nonneg hx]
        exact hL
      exact actual_native_hirzebruch_section_fibre_higher k h s hs x.toNat y L hL'
        (d+2) (by omega)
  | @step Y π f r t T m hm distinct S F E _ _ ih =>
    obtain ⟨_,c⟩ := actual_native_ruled_marked_stage_extend_euler_canonical
      h π S F E ih m hm distinct
    exact c

end
end BiranII.V094AnySection
