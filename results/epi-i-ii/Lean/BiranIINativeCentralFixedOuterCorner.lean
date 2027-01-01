import BiranIINativeCentralMultiSeam

/-! The actual central section equalizer realizes a fixed-outer corner once its actual
restrictions have the previously constructed fixed-prebase trace-square and actual moved jet
image. This is NOT an abstract selectability assumption: it is a transport of the one native
central equalizer under explicit linear maps induced by the genuine original seam comparisons.
The geometric construction of those map identities remains in the callers. -/
namespace BiranII.NativeCentralFixedOuterCorner
open AlgebraicGeometry CategoryTheory BiranII
open BiranII.NativeCentralMultiSeam BiranII.NativeClosedLineDiagram
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.SelectedClosedLineEqualizerCore
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
variable [FiniteDimensional k (nativeClosedGlobalLine I M)]
variable [∀ i, FiniteDimensional k (nativeClosedGlobalLine (J i) M)]

theorem actual_native_central_fixed_outer_corner
    (hEq : SelectedClosedLineEqualizer I J M)
    {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (d : ι → ℕ) (eV : V ≃ₗ[k] nativeClosedGlobalLine I M)
    (eT : ∀ i, nativeClosedGlobalLine (I ⊔ J i) M ≃ₗ[k] Layer k (d i))
    (rFixed : ∀ i, V →ₗ[k] Layer k (d i))
    (W : ∀ i, Submodule k (Layer k (d i)))
    (hOuter : ∀ i x, eT i (nativeCentralStrictMap k I J M i (eV x)) = rFixed i x)
    (hRange : ∀ i, (range (nativeCentralVerticalMap k I J M i)).map (eT i).toLinearMap = W i)
    (c : ι → ℕ)
    (hBest : bestCorner (outerCount rFixed) (fun i => (c i : ℤ)) Finset.univ ∅
      (finrank k (accepted rFixed W Finset.univ) : ℤ)) :
    bestCorner (outerCount rFixed) (fun i => (c i : ℤ)) Finset.univ ∅
      ((finrank k Γ(M,⊤) : ℤ) -
        ∑ i, (finrank k (ker (nativeCentralVerticalMap k I J M i)) : ℤ)) := by
  let r := nativeCentralStrictMap k I J M
  let s := nativeCentralVerticalMap k I J M
  have hOuter' (i : ι) (x : V) : eT i (r i (eV x)) = rFixed i x := hOuter i x
  have hRange' (i : ι) : (range (s i)).map (eT i).toLinearMap = W i := hRange i
  let P := accepted r (fun i => range (s i)) Finset.univ
  let Q := accepted rFixed W Finset.univ
  have hMem (x : V) : eV x ∈ P ↔ x ∈ Q := by
    change eV x ∈ accepted r (fun i => range (s i)) Finset.univ ↔ x ∈ accepted rFixed W Finset.univ
    unfold accepted
    rw [mem_common,mem_common]
    constructor
    · intro h i hi
      have hx := h i hi
      change r i (eV x) ∈ range (s i) at hx
      change rFixed i x ∈ W i
      have hm : eT i (r i (eV x)) ∈ (range (s i)).map (eT i).toLinearMap :=
        Submodule.mem_map.mpr ⟨r i (eV x),hx,rfl⟩
      rw [hRange' i,hOuter' i x] at hm
      exact hm
    · intro h i hi
      have hx := h i hi
      change rFixed i x ∈ W i at hx
      rw [← hRange' i] at hx
      obtain ⟨y,hy,hy'⟩ := Submodule.mem_map.mp hx
      have he : y = r i (eV x) := (eT i).injective (hy'.trans (hOuter' i x).symm)
      change r i (eV x) ∈ range (s i)
      exact he ▸ hy
  have hMap : Q.map eV.toLinearMap = P := by
    ext z
    obtain ⟨x,rfl⟩ := eV.surjective z
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp h
      have hxy : y = x := eV.injective he
      exact (hMem x).mpr (hxy ▸ hy)
    · intro h
      exact Submodule.mem_map.mpr ⟨x,(hMem x).mp h,rfl⟩
  have hDimP : finrank k P = finrank k Q := by
    rw [← hMap,LinearEquiv.finrank_map_eq]
  have hDim := actual_native_central_sections_multiSeam_dimension k I J M hEq
  change finrank k Γ(M,⊤) = (∑ i, finrank k (ker (s i))) + finrank k P at hDim
  have hDiff : (finrank k Γ(M,⊤) : ℤ) - ∑ i, (finrank k (ker (s i)) : ℤ) =
      (finrank k Q : ℤ) := by
    rw [hDim,Nat.cast_add,Nat.cast_sum,hDimP]
    omega
  change bestCorner (outerCount rFixed) (fun i => (c i : ℤ)) Finset.univ ∅
    ((finrank k Γ(M,⊤) : ℤ) - ∑ i, (finrank k (ker (s i)) : ℤ))
  rw [hDiff]
  exact hBest

end
end BiranII.NativeCentralFixedOuterCorner
