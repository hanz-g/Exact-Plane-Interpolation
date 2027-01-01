import EPIActualNativeFrameTransport
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.Compactness.Compact
/-! The actual finite affine cover for one native framed module on a
proper surface (more generally a compact separated scheme over a
field). The pairwise intersections are the genuine affine overlaps,
and each obtains the restriction of its first actual frame. -/
namespace BiranII.NativeFiniteAffineFrameCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_finite_affine_frame_cover
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ (s : Finset X) (U : s → X.Opens),
      (⊤ : X.Opens) ≤ (⨆ i, U i) ∧
      (∀ i, IsAffineOpen (U i) ∧
        Nonempty (SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι)) ∧
      (∀ i j, IsAffineOpen (U i ⊓ U j) ∧
        Nonempty (SheafOfModules.unit (U i ⊓ U j).toScheme.ringCatSheaf ≅
          M.restrict (U i ⊓ U j).ι)) := by
  classical
  have hEach (x : X) : ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧
      Nonempty (SheafOfModules.unit W.toScheme.ringCatSheaf ≅ M.restrict W.ι) := by
    obtain ⟨U,_hU,hx,⟨e⟩⟩ := hM ⊤ x (Opens.mem_top x)
    obtain ⟨W,hW,hxW,hWU⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨W,hW,hxW,⟨restrictNativeFrame M (homOfLE (show W ≤ U from hWU)) e⟩⟩
  choose W hW hxW heW using hEach
  have hCov : (Set.univ : Set X) ⊆ ⋃ x, (W x : Set X) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,hxW x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen) hCov
  let U : s → X.Opens := fun i => W i.val
  have hU : (⊤ : X.Opens) ≤ ⨆ i, U i := by
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨his,hxi⟩ := Set.mem_iUnion.mp hi
    exact Opens.mem_iSup.mpr ⟨⟨i,his⟩,hxi⟩
  have hAff (i : s) : IsAffineOpen (U i) := hW i.val
  have hFr (i : s) : Nonempty
      (SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι) := heW i.val
  let _ : IsAffineHom (pullback.diagonal (X ↘ Spec (CommRingCat.of k))) := inferInstance
  have hInf (i j : s) : IsAffineOpen (U i ⊓ U j) :=
    isAffineHom_diagonal_iff.mp
      (inferInstance : IsAffineHom (pullback.diagonal (X ↘ Spec (CommRingCat.of k))))
      ⊤ (isAffineOpen_top _) (U i) (by simp) (U j) (by simp) (hAff i) (hAff j)
  exact ⟨s,U,hU,fun i => ⟨hAff i,hFr i⟩,fun i j =>
    ⟨hInf i j,⟨restrictNativeFrame M (homOfLE inf_le_left) (Classical.choice (hFr i))⟩⟩⟩

end
end BiranII.NativeFiniteAffineFrameCover
