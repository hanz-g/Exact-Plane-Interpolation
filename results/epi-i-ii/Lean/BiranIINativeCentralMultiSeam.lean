import BiranIINativeSelectedClosedLineLinearEqualizer

/-! Connect the previously strict native central closed-line equalizer
to the actual Paper-II finite seam algebra already proved in BiranIIMulti
and BiranIICentral. No repetition of the central dimension or corner proof.
All linear maps here are literal actual closed module restrictions. -/
namespace BiranII.NativeCentralMultiSeam
open AlgebraicGeometry CategoryTheory
open BiranII.NativeClosedLineDiagram BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.SelectedClosedLineEqualizerCore
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type v} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)

def nativeCentralStrictMap (a : ι) :
    nativeClosedGlobalLine I M →ₗ[k] nativeClosedGlobalLine (I ⊔ J a) M :=
  nativeActualGroundSectionsMap k (actualClosedLineRestriction (show I ≤ I ⊔ J a from le_sup_left) M)

def nativeCentralVerticalMap (a : ι) :
    nativeClosedGlobalLine (J a) M →ₗ[k] nativeClosedGlobalLine (I ⊔ J a) M :=
  nativeActualGroundSectionsMap k (actualClosedLineRestriction (show J a ≤ I ⊔ J a from le_sup_right) M)

theorem native_central_difference_kernel_eq_multiSeam :
    LinearMap.ker (nativeSelectedClosedLineDifference k I J M) =
      BiranII.multiSeam (nativeCentralStrictMap k I J M) (nativeCentralVerticalMap k I J M) := by
  ext z
  rcases z with ⟨x,y⟩
  rw [LinearMap.mem_ker,BiranII.mem_multiSeam]
  constructor
  · intro h i
    have hi := congrFun h i
    change (nativeCentralStrictMap k I J M i) x -
      (nativeCentralVerticalMap k I J M i) (y i) = 0 at hi
    exact sub_eq_zero.mp hi
  · intro h
    funext i
    change (nativeCentralStrictMap k I J M i) x -
      (nativeCentralVerticalMap k I J M i) (y i) = 0
    exact sub_eq_zero.mpr (h i)

theorem actual_native_central_sections_multiSeam (hEq : SelectedClosedLineEqualizer I J M) :
    ∃ e : Γ(M,⊤) ≃ₗ[k]
      BiranII.multiSeam (nativeCentralStrictMap k I J M) (nativeCentralVerticalMap k I J M),
      ∀ s : Γ(M,⊤),
        (e s).val.1 = (nativePushPullLineUnit I.subschemeι M).app ⊤ s ∧
        ∀ i, (e s).val.2 i = (nativePushPullLineUnit (J i).subschemeι M).app ⊤ s := by
  obtain ⟨e,he⟩ := actual_native_selected_closed_line_linear_equalizer k I J M hEq
  let i := LinearEquiv.ofEq _ _ (native_central_difference_kernel_eq_multiSeam k I J M)
  exact ⟨e.trans i,he⟩

theorem actual_native_central_sections_multiSeam_dimension
    [Fintype ι] [FiniteDimensional k (nativeClosedGlobalLine I M)]
    [∀ a, FiniteDimensional k (nativeClosedGlobalLine (J a) M)]
    (hEq : SelectedClosedLineEqualizer I J M) :
    Module.finrank k Γ(M,⊤) =
      (∑ a, Module.finrank k (LinearMap.ker (nativeCentralVerticalMap k I J M a))) +
      Module.finrank k (BiranII.accepted (nativeCentralStrictMap k I J M)
        (fun a => LinearMap.range (nativeCentralVerticalMap k I J M a)) Finset.univ) := by
  obtain ⟨e,_⟩ := actual_native_central_sections_multiSeam k I J M hEq
  exact e.finrank_eq.trans (BiranII.multi_dim (nativeCentralStrictMap k I J M)
    (nativeCentralVerticalMap k I J M))

theorem actual_native_central_sections_corner_lower
    [DecidableEq ι] [Fintype ι]
    [FiniteDimensional k (nativeClosedGlobalLine I M)]
    [∀ a, FiniteDimensional k (nativeClosedGlobalLine (J a) M)]
    [∀ a, FiniteDimensional k (nativeClosedGlobalLine (I ⊔ J a) M)]
    (hEq : SelectedClosedLineEqualizer I J M) (T : Finset ι) :
    (∑ a, (Module.finrank k (LinearMap.ker (nativeCentralVerticalMap k I J M a)) : ℤ)) +
      BiranII.outerCount (nativeCentralStrictMap k I J M) T -
      ∑ a ∈ Finset.univ \ T, (BiranII.codim (LinearMap.range (nativeCentralVerticalMap k I J M a)) : ℤ)
      ≤ (Module.finrank k Γ(M,⊤) : ℤ) := by
  obtain ⟨e,_⟩ := actual_native_central_sections_multiSeam k I J M hEq
  rw [e.finrank_eq]
  exact BiranII.central_lower (nativeCentralStrictMap k I J M)
    (nativeCentralVerticalMap k I J M) T

end
end BiranII.NativeCentralMultiSeam
