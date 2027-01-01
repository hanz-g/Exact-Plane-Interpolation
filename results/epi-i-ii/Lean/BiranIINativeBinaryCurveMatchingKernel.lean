import BiranIINativeProperFiniteUnionMatchingEuler

/-! Paper II Proposition 2.2 literally for two components. Collapse
the already verified Unit-indexed native matching difference to the
binary difference of the actual restriction maps. This changes only
the redundant Unit label, not either actual component or seam. -/
namespace BiranII.NativeBinaryCurveMatchingKernel
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeProperFiniteUnionMatchingEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable (I J : X.IdealSheafData) (M : X.Modules)

/-- The literal two-component difference on the actual common curve. -/
def nativeBinaryClosedLineDifference :
    (nativeClosedGlobalLine I M × nativeClosedGlobalLine J M) →ₗ[k]
      nativeClosedGlobalLine (I ⊔ J) M :=
  (nativeActualGroundSectionsMap k (actualClosedLineRestriction
    (show I ≤ I ⊔ J from le_sup_left) M)).comp
      (LinearMap.fst k (nativeClosedGlobalLine I M) (nativeClosedGlobalLine J M)) -
  (nativeActualGroundSectionsMap k (actualClosedLineRestriction
    (show J ≤ I ⊔ J from le_sup_right) M)).comp
      (LinearMap.snd k (nativeClosedGlobalLine I M) (nativeClosedGlobalLine J M))

/-- The Unit-indexed matching kernel and the original binary kernel
have the same literal two restrictions. -/
def nativeBinaryClosedLineKernelEquiv :
    LinearMap.ker (nativeSelectedClosedLineDifference k I (fun _ : Unit => J) M) ≃ₗ[k]
      LinearMap.ker (nativeBinaryClosedLineDifference k I J M) where
  toFun z := ⟨(z.val.1,z.val.2 ()),by
    apply LinearMap.mem_ker.mpr
    have h := congrFun (LinearMap.mem_ker.mp z.property) ()
    exact h⟩
  invFun z := ⟨(z.val.1,fun _ => z.val.2),by
    apply LinearMap.mem_ker.mpr
    funext _
    exact LinearMap.mem_ker.mp z.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      cases i
      rfl
  right_inv z := by
    apply Subtype.ext
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual central global sections are precisely the kernel of the
difference of the two actual curve restrictions, with their literal
adjunction units as the two coordinates. -/
theorem actual_native_binary_closed_line_matching_kernel
    (hWhole : I ⊓ J = ⊥)
    (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :
    ∃ e : Γ(M,⊤) ≃ₗ[k] LinearMap.ker (nativeBinaryClosedLineDifference k I J M),
      ∀ s : Γ(M,⊤),
        (e s).val.1 = (nativePushPullLineUnit I.subschemeι M).app ⊤ s ∧
        (e s).val.2 = (nativePushPullLineUnit J.subschemeι M).app ⊤ s := by
  let JJ : Unit → X.IdealSheafData := fun _ => J
  have hD : Pairwise (fun i j => JJ i ⊔ JJ j = ⊤) := by
    intro i j h
    exact (h (Subsingleton.elim _ _)).elim
  have hW : I ⊓ (⨅ i, JJ i) = ⊥ := by
    change I ⊓ (⨅ _ : Unit,J) = ⊥
    simpa only [iInf_const] using hWhole
  obtain ⟨_,e,he⟩ := actual_native_invertible_union_matching_row_kernel k I JJ hD hW M hM
  refine ⟨e.trans (nativeBinaryClosedLineKernelEquiv k I J M),fun s => ?_⟩
  exact ⟨(he s).1,(he s).2 ()⟩

end
end BiranII.NativeBinaryCurveMatchingKernel
