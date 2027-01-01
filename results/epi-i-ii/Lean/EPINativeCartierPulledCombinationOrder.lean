import EPINativeCartierRationalRatio
import EPINativePulledLineCombinationLocalUnit
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-! A scalar linear combination generating at the actual scalar
prime has the same rational order as the pulled original frame
generating at its image. The local coefficient is an actual
regular function on the pulled nonvanishing open; the coefficient
germ is a unit because the given native section generates there.
No pullback identification for Cartier divisor sheaves is assumed. -/
namespace EPI.NativeCartierPulledCombinationOrder
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open EPI.NativeCartierRationalSectionBasis EPI.NativeCartierRationalRatio
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_cartier_pulled_combination_order_nonzero
    {k L : Type u} [Field k] [Field L] {n : ℕ}
    {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X'] [IsLocallyNoetherian X']
    [X.Over (Spec (CommRingCat.of k))] [X'.Over (Spec (CommRingCat.of L))]
    [Nonempty (⊤ : X.Opens)]
    (g : X' ⟶ X) [IsDominant g]
    (D : Scheme.CartierDivisor X) (b : Fin (n+1) → Γ(D.sheaf,⊤))
    (c : Fin n → L) (ξ : CodimensionOnePoint X') (j : Fin (n+1))
    (hFrame : g (ξ : X') ∈ D.sheaf.nonvanishingLocus (b j)) :
    let T' := (Scheme.Modules.pullback g).obj D.sheaf
    let pb (t : Γ(D.sheaf,⊤)) : Γ(T',⊤) := g.pullbackSections D.sheaf ⊤ t
    let s : Γ(T',⊤) := pb (b 0) + ∑ i : Fin n, c i • pb (b i.succ)
    (ξ : X') ∈ T'.nonvanishingLocus s →
    (g.functionFieldMap.hom (nativeCartierRationalRead k D (b 0)) +
      ∑ i : Fin n, algebraMap L X'.functionField (c i) *
        g.functionFieldMap.hom (nativeCartierRationalRead k D (b i.succ))) ≠ 0 ∧
    X'.ord (g.functionFieldMap.hom (nativeCartierRationalRead k D (b 0)) +
      ∑ i : Fin n, algebraMap L X'.functionField (c i) *
        g.functionFieldMap.hom (nativeCartierRationalRead k D (b i.succ))) (ξ : X') =
      X'.ord (g.functionFieldMap.hom (nativeCartierRationalRead k D (b j))) (ξ : X') := by
  classical
  intro _T' _pb _s hS
  let _ : SheafOfModules.isInvertible X D.sheaf := D.toInvertibleSheaf.property
  let bD : ULift.{u} (Fin (n+1)) → Γ(D.toInvertibleSheaf.obj,⊤) := fun z => b z.down
  let jD : ULift.{u} (Fin (n+1)) := ULift.up j
  let U : X.Opens := D.toInvertibleSheaf.obj.nonvanishingLocus (bD jD)
  let V : X'.Opens := g ⁻¹ᵁ U
  have hξV : (ξ : X') ∈ V := hFrame
  let _ : Nonempty U := ⟨⟨g (ξ : X'),hFrame⟩⟩
  let _ : Nonempty V := ⟨⟨(ξ : X'),hξV⟩⟩
  let a (i : Fin (n+1)) : Γ(X,U) := by
    change Γ(X,D.toInvertibleSheaf.obj.nonvanishingLocus (bD jD))
    exact D.toInvertibleSheaf.sectionRatio bD jD (ULift.up i)
  let q : Γ(X,U) →+* Γ(X',V) := (g.app U).hom
  let scalarU (r : L) : Γ(X',V) := (X'.baseRingToStructurePresheaf L).app (op V) r
  let A : Γ(X',V) := q (a 0) + ∑ i : Fin n, scalarU (c i) * q (a i.succ)
  have hBasic : (ξ : X') ∈ X'.basicOpen A :=
    NativePulledLineCombinationLocalUnit.actual_native_pulled_line_combination_local_unit
      g D.toInvertibleSheaf bD jD (ULift.up 0) (fun i => ULift.up i.succ) c (ξ : X') hFrame hS
  have hUnit : IsUnit (X'.presheaf.germ V (ξ : X') hξV A) :=
    (X'.mem_basicOpen A (ξ : X') hξV).mp hBasic
  let R : Γ(X',V) →+* X'.functionField := (X'.germToFunctionField V).hom
  let β : X.functionField →+* X'.functionField := g.functionFieldMap.hom
  let f (i : Fin (n+1)) := nativeCartierRationalRead k D (b i)
  have hOrdA : X'.ord (R A) (ξ : X') = 0 := by
    change X'.ord (X'.germToFunctionField V A) (ξ : X') = 0
    rw [← X'.algebraMap_germ_eq_germToFunctionField hξV A]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit hUnit
  have hANZ : R A ≠ 0 := by
    change X'.germToFunctionField V A ≠ 0
    rw [← X'.algebraMap_germ_eq_germToFunctionField hξV A]
    exact Scheme.algebraMap_functionField_ne_zero hUnit.ne_zero
  have hFrameNZ : b j ≠ 0 := by
    intro h0
    have hBad := hFrame
    rw [h0,nonvanishingLocus_zero] at hBad
    exact hBad
  have hfNZ : f j ≠ 0 := by
    intro h0
    apply hFrameNZ
    apply actual_native_cartier_rational_read_injective k D
    exact h0.trans (map_zero _).symm
  have hβNZ : β (f j) ≠ 0 := (map_ne_zero_iff _ β.injective).mpr hfNZ
  have hRat (i : Fin (n+1)) : f i = X.germToFunctionField U (a i) * f j :=
    actual_native_cartier_rational_section_ratio (k:=k) D bD jD (ULift.up i) hFrame
  have hGerm (i : Fin (n+1)) : R (q (a i)) = β (X.germToFunctionField U (a i)) :=
    (ConcreteCategory.congr_hom (g.germToFunctionField_functionFieldMap U) (a i)).symm
  have hRat' (i : Fin (n+1)) : β (f i) = R (q (a i)) * β (f j) := by
    rw [hRat i,map_mul,← hGerm i]
  have hScalarRead (r : L) : R (scalarU r) = algebraMap L X'.functionField r :=
    Scheme.germToFunctionField_baseRingToStructurePresheaf_app (X:=X') (k:=L) V r
  have hARead : R A = R (q (a 0)) + ∑ i : Fin n,
      algebraMap L X'.functionField (c i) * R (q (a i.succ)) := by
    change R (q (a 0) + ∑ i : Fin n, scalarU (c i) * q (a i.succ)) = _
    rw [map_add,map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hScalarRead]
  have hF : β (f 0) + ∑ i : Fin n, algebraMap L X'.functionField (c i) * β (f i.succ) =
      R A * β (f j) := by
    rw [hARead,add_mul,Finset.sum_mul,hRat' 0]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hRat' i.succ,mul_assoc]
  change (β (f 0) + ∑ i : Fin n,
    algebraMap L X'.functionField (c i) * β (f i.succ)) ≠ 0 ∧
    X'.ord (β (f 0) + ∑ i : Fin n,
      algebraMap L X'.functionField (c i) * β (f i.succ)) (ξ : X') =
      X'.ord (β (f j)) (ξ : X')
  refine ⟨fun h0 => (mul_ne_zero hANZ hβNZ) (hF.symm.trans h0),?_⟩
  calc
    _ = X'.ord (R A * β (f j)) (ξ : X') :=
      congrArg (fun r : X'.functionField => X'.ord r (ξ : X')) hF
    _ = _ := by rw [Scheme.ord_mul hANZ hβNZ,hOrdA,zero_add]

theorem actual_native_cartier_pulled_combination_order
    {k L : Type u} [Field k] [Field L] {n : ℕ}
    {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X'] [IsLocallyNoetherian X']
    [X.Over (Spec (CommRingCat.of k))] [X'.Over (Spec (CommRingCat.of L))]
    [Nonempty (⊤ : X.Opens)]
    (g : X' ⟶ X) [IsDominant g]
    (D : Scheme.CartierDivisor X) (b : Fin (n+1) → Γ(D.sheaf,⊤))
    (c : Fin n → L) (ξ : CodimensionOnePoint X') (j : Fin (n+1))
    (hFrame : g (ξ : X') ∈ D.sheaf.nonvanishingLocus (b j)) :
    let T' := (Scheme.Modules.pullback g).obj D.sheaf
    let pb (t : Γ(D.sheaf,⊤)) : Γ(T',⊤) := g.pullbackSections D.sheaf ⊤ t
    let s : Γ(T',⊤) := pb (b 0) + ∑ i : Fin n, c i • pb (b i.succ)
    (ξ : X') ∈ T'.nonvanishingLocus s →
    X'.ord (g.functionFieldMap.hom (nativeCartierRationalRead k D (b 0)) +
      ∑ i : Fin n, algebraMap L X'.functionField (c i) *
        g.functionFieldMap.hom (nativeCartierRationalRead k D (b i.succ))) (ξ : X') =
      X'.ord (g.functionFieldMap.hom (nativeCartierRationalRead k D (b j))) (ξ : X') := by
  intro T' pb s hS
  exact (actual_native_cartier_pulled_combination_order_nonzero g D b c ξ j hFrame hS).2

end
end EPI.NativeCartierPulledCombinationOrder
