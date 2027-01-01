import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Module.Pi
/-! The true native module global sections on a scheme over k are the
kernel of its literal open-cover pairwise restriction difference.
The section maps use the actual ground scalar, so this can later
be tensored with a field extension. No abstract proxy for Γ. -/
namespace BiranII.NativeGroundOpenCoverEqualizer
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open TopCat.Presheaf
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable (M : X.Modules) {ι : Type v} (U : ι → X.Opens)

def nativeGroundCoverDifference :
    let _ : ∀ i : ι, Module k Γ(M,U i) := fun i => sectionsBaseModule k M (U i)
    let _ : ∀ ij : ι × ι, Module k Γ(M,U ij.1 ⊓ U ij.2) :=
      fun ij => sectionsBaseModule k M (U ij.1 ⊓ U ij.2)
    (∀ i : ι, Γ(M,U i)) →ₗ[k] ∀ ij : ι × ι, Γ(M,U ij.1 ⊓ U ij.2) := by
  intro hV hW
  let _ : ∀ i : ι, Module k Γ(M,U i) := hV
  let _ : ∀ ij : ι × ι, Module k Γ(M,U ij.1 ⊓ U ij.2) := hW
  let F := (sectionsBasePresheafFunctor k).obj M
  exact LinearMap.pi fun ij =>
    ((F.map (homOfLE (show U ij.1 ⊓ U ij.2 ≤ U ij.1 from inf_le_left)).op).hom.comp
      (LinearMap.proj ij.1)) -
    ((F.map (homOfLE (show U ij.1 ⊓ U ij.2 ≤ U ij.2 from inf_le_right)).op).hom.comp
      (LinearMap.proj ij.2))

def nativeGroundCoverRestrict :
    let _ : ∀ i : ι, Module k Γ(M,U i) := fun i => sectionsBaseModule k M (U i)
    Γ(M,⊤) →ₗ[k] ∀ i : ι, Γ(M,U i) := by
  intro hV
  let _ : ∀ i : ι, Module k Γ(M,U i) := hV
  let F := (sectionsBasePresheafFunctor k).obj M
  exact LinearMap.pi fun i =>
    (F.map (U i).leTop.op).hom.comp (globalSectionsLinearEquivSectionsBaseTop k M).toLinearMap

theorem actual_native_ground_cover_global_sections
    (hCov : (⊤ : X.Opens) ≤ ⨆ i, U i) :
    let _ : ∀ i : ι, Module k Γ(M,U i) := fun i => sectionsBaseModule k M (U i)
    let _ : ∀ ij : ι × ι, Module k Γ(M,U ij.1 ⊓ U ij.2) :=
      fun ij => sectionsBaseModule k M (U ij.1 ⊓ U ij.2)
    ∃ e : Γ(M,⊤) ≃ₗ[k] LinearMap.ker (nativeGroundCoverDifference k M U),
      ∀ (s : Γ(M,⊤)) i, (e s).val i = M.presheaf.map (U i).leTop.op s := by
  intro hV hW
  let _ : ∀ i : ι, Module k Γ(M,U i) := hV
  let _ : ∀ ij : ι × ι, Module k Γ(M,U ij.1 ⊓ U ij.2) := hW
  let d := nativeGroundCoverDifference k M U
  let f := nativeGroundCoverRestrict k M U
  have hf (s : Γ(M,⊤)) (i : ι) : f s i = M.presheaf.map (U i).leTop.op s := rfl
  have hd (v : ∀ i : ι, Γ(M,U i)) (i j : ι) :
      d v (i,j) = M.presheaf.map (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op (v i) -
        M.presheaf.map (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op (v j) := rfl
  have hcomp (s : Γ(M,⊤)) : f s ∈ LinearMap.ker d := by
    rw [LinearMap.mem_ker]
    funext ij
    rw [hd,hf,hf]
    change _ - _ = 0
    rw [sub_eq_zero,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← M.presheaf.map_comp,← M.presheaf.map_comp]
    rfl
  let fK : Γ(M,⊤) →ₗ[k] LinearMap.ker d := f.codRestrict (LinearMap.ker d) hcomp
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  have hInj : Function.Injective fK := by
    intro s t h
    apply S.eq_of_locally_eq' U ⊤ (fun i => (U i).leTop) hCov
    intro i
    exact (hf s i).symm.trans ((congrArg (fun x : LinearMap.ker d => x.val i) h).trans (hf t i))
  have hSurj : Function.Surjective fK := by
    intro x
    let v := x.val
    have hv : IsCompatible M.presheaf U v := by
      intro i j
      have hzero : d v (i,j) = 0 := congrFun (LinearMap.mem_ker.mp x.property) (i,j)
      rw [hd] at hzero
      exact sub_eq_zero.mp hzero
    obtain ⟨s,hs,_⟩ := S.existsUnique_gluing' U ⊤ (fun i => (U i).leTop) hCov v hv
    refine ⟨s,Subtype.ext (funext fun i => ?_)⟩
    exact (hf s i).trans (hs i)
  exact ⟨LinearEquiv.ofBijective fK ⟨hInj,hSurj⟩,hf⟩
end
end BiranII.NativeGroundOpenCoverEqualizer
