import EPINativeCartierIntegralMovingBound
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-! If the actual scalar extension of a native line class is represented
by an actual reduced prime member, the integral-member Clifford bound
holds for the original native line. The Cartier member exists on that
scalar surface; cohomology, self-intersection, and the Euler linear
part are transported along the very same Cartesian scalar map. -/
namespace EPI.NativeScalarIntegralMemberBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_scalar_integral_member_moving_bound
    {k L : Type u} [Field k] [Field L] [IsAlgClosed L] [Algebra k L]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [Y.Over (Spec (CommRingCat.of L))] [X.IsProjectiveOver k] [Y.IsProjectiveOver L]
    [IsIntegral X] [IsIntegral Y]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (A : InvertibleSheaf X) (z : CodimensionOnePoint Y) :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (CommRingCat.of L))
    ∀ (_hClass : LineBundleClass.pullback g (mk A) = primeDivisorClass z)
    (_hSquare : 0 ≤ classIntersectionNumber k X (mk A) (mk A))
    (_hLinear : eulerCharLinearForm k hdimX (Additive.ofMul (mk A)) ≤ 0),
    2 * (Module.finrank k Γ(A.obj,⊤) : ℤ) ≤ classIntersectionNumber k X (mk A) (mk A) + 4 := by
  intro hClass hSquare hLinear
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (CommRingCat.of L))
  let _ : IsProper (X ↘ Spec (CommRingCat.of k)) := inferInstance
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (CommRingCat.of k))
  let _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (CommRingCat.of k))
  let I : Y.IdealSheafData := vanishingIdeal (⟨closure {(z : Y)},isClosed_closure⟩ : Closeds Y)
  let hI : I.IsEffectiveCartier := isEffectiveCartier_vanishingIdeal_closure_singleton z.property
  let _ : IsIntegral I.subscheme := inferInstanceAs
    (IsIntegral (vanishingIdeal (⟨closure {(z : Y)},isClosed_closure⟩ : Closeds Y)).subscheme)
  have hdimI : topologicalKrullDim I.subscheme ≤ 1 := by
    change topologicalKrullDim
      (vanishingIdeal (⟨closure {(z : Y)},isClosed_closure⟩ : Closeds Y)).subscheme ≤ 1
    rw [← topologicalKrullDim_range_of_isPreimmersion (vanishingIdeal _).subschemeι,
      range_subschemeι,coe_support_vanishingIdeal]
    refine TauCeti.topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ ?_
    · intro y
      exact WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans hdimY)
    · exact Order.coheight_ne_zero.mp (by simp [z.property])
  let B : LineBundleClass X := mk A
  let C : LineBundleClass Y := LineBundleClass.pullback g B
  have hIC : (mk hI.toInvertibleSheaf)⁻¹ = C := hClass.symm
  have hSq : classIntersectionNumber L Y C C = classIntersectionNumber k X B B := by
    change classIntersectionNumber L Y (LineBundleClass.pullback g B) (LineBundleClass.pullback g B) = _
    rw [classIntersectionNumber_eq,classIntersectionNumber_eq]
    simp only [← LineBundleClass.pullback_one g,← LineBundleClass.pullback_inv,
      ← LineBundleClass.pullback_mul,LineBundleClass.eulerCharBelow_pullback H]
  have hLin : eulerCharLinearForm L hdimY (Additive.ofMul C) =
      eulerCharLinearForm k hdimX (Additive.ofMul B) := by
    change eulerCharLinearForm L hdimY (Additive.ofMul (LineBundleClass.pullback g B)) = _
    simp only [eulerCharLinearForm_apply,toMul_ofMul,← LineBundleClass.pullback_inv,
      LineBundleClass.eulerCharBelow_pullback H]
  have hAeq : mk ((InvertibleSheaf.pullback g).obj A) = mk hI.toInvertibleSheaf.dual :=
    (LineBundleClass.pullback_mk g A).symm.trans
      (hIC.symm.trans (LineBundleClass.inv_mk hI.toInvertibleSheaf))
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hAeq
  have hRank : Module.finrank L (Cohomology hI.toInvertibleSheaf.dual.obj 0) =
      Module.finrank k Γ(A.obj,⊤) := by
    calc
      _ = Module.finrank L (Cohomology ((InvertibleSheaf.pullback g).obj A).obj 0) :=
        (finrank_cohomology_congr L e 0).symm
      _ = _ := by
        rw [InvertibleSheaf.pullback_obj_obj,finrank_cohomology_pullback_eq_of_isPullback H,
          finrank_cohomology_zero_eq_finrank_globalSections]
  have hSq' : 0 ≤ classIntersectionNumber L Y (mk hI.toInvertibleSheaf)⁻¹
      (mk hI.toInvertibleSheaf)⁻¹ := by
    rw [hIC,hSq]
    exact hSquare
  have hLin' : eulerCharLinearForm L hdimY (Additive.ofMul (mk hI.toInvertibleSheaf)⁻¹) ≤ 0 := by
    rw [hIC,hLin]
    exact hLinear
  have hBound := EPI.NativeCartierIntegralMovingBound.actual_native_integral_member_moving_bound
    L hdimY I hI hdimI hSq' hLin'
  rw [hRank,hIC,hSq] at hBound
  exact hBound

end
end EPI.NativeScalarIntegralMemberBound
