import EPISchemeNativeKernelRangeGluing
import EPISchemeNativeKernelInclusion

/-! The same ambient inclusion can be compared with the native kernel
on two genuine opens. The input does not assume global injectivity. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeNativeKernelSameInclusionTwoOpens

universe u
variable {Y : Scheme.{u}} {P M Q : Y.Modules}

/-- All local hypotheses concern the same module maps. The two opens need
not be affine, and neither exactness nor surjectivity of global sections
is used. The native kernel isomorphism commutes with precisely j. -/
theorem actual_kernel_iso_and_top_lifts_of_two_open_ranges
    (j : P ⟶ M) (q : M ⟶ Q) (A B : Y.Opens) (hAB : A ⊔ B = ⊤)
    (hA : ∀ T : Y.Opens, T ≤ A → Function.Injective (j.app T) ∧
      LinearMap.range (j.appₗ T) = (q.appₗ T).ker)
    (hB : ∀ T : Y.Opens, T ≤ B → Function.Injective (j.app T) ∧
      LinearMap.range (j.appₗ T) = (q.appₗ T).ker) :
    (∃ e : P ≅ kernel q, e.hom ≫ kernel.ι q = j) ∧
      ∀ z : Γ(M, (⊤ : Y.Opens)), q.app ⊤ z = 0 ↔
        ∃! s : Γ(P, (⊤ : Y.Opens)), j.app ⊤ s = z := by
  let V : Bool → Y.Opens := fun b => match b with
    | false => B
    | true => A
  have hV : (⨆ b, V b) = (⊤ : Y.Opens) := by
    apply le_antisymm le_top
    have hL : A ≤ ⨆ b, V b := le_iSup V true
    have hR : B ≤ ⨆ b, V b := le_iSup V false
    exact hAB.ge.trans (sup_le hL hR)
  have hLocal (T : Y.Opens) (b : Bool) (hT : T ≤ V b) :
      Function.Injective (j.app T) ∧ LinearMap.range (j.appₗ T) = (q.appₗ T).ker := by
    cases b with
    | false => exact hB T hT
    | true => exact hA T hT
  have hInj (U : Y.Opens) : Function.Injective (j.app U) := by
    intro s t hst
    let D : Bool → Y.Opens := fun b => U ⊓ V b
    let k (b : Bool) : D b ⟶ U := homOfLE inf_le_left
    have hCover : U ≤ ⨆ b, D b := by
      intro x hx
      have hTop : x ∈ (⊤ : Y.Opens) := Opens.mem_top x
      have hxV : x ∈ (⨆ b, V b) := hV.ge hTop
      obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hxV
      exact Opens.mem_iSup.mpr ⟨b, Opens.mem_inf.mpr ⟨hx, hb⟩⟩
    let FP : TopCat.Sheaf AddCommGrpCat Y := ⟨P.presheaf, P.isSheaf⟩
    apply FP.eq_of_locally_eq' D U k hCover
    intro b
    apply (hLocal (D b) b inf_le_right).1
    exact (j.mapPresheaf.naturality_apply (k b).op s).trans
      ((congrArg (fun z : Γ(M, U) => M.presheaf.map (k b).op z) hst).trans
        (j.mapPresheaf.naturality_apply (k b).op t).symm)
  have hRange (U : Y.Opens) : LinearMap.range (j.appₗ U) = (q.appₗ U).ker :=
    EPI.SchemeNativeKernelRangeGluing.range_eq_kernel_of_open_cover j q V hV hInj
      (fun T b hb => (hLocal T b hb).2) U
  refine ⟨⟨EPI.SchemeNativeKernelInclusion.actualKernelIsoOfSectionRange j q hRange hInj,
    EPI.SchemeNativeKernelInclusion.actualKernelIsoOfSectionRange_hom_ι j q hRange hInj⟩, ?_⟩
  intro z
  constructor
  · intro hz
    have hk : z ∈ (q.appₗ ⊤).ker := LinearMap.mem_ker.mpr
      ((Scheme.Modules.Hom.appₗ_apply q ⊤ z).trans hz)
    have hr : z ∈ LinearMap.range (j.appₗ ⊤) := (hRange ⊤).symm ▸ hk
    obtain ⟨s, hs⟩ := LinearMap.mem_range.mp hr
    have hs' : j.app ⊤ s = z := (Scheme.Modules.Hom.appₗ_apply j ⊤ s).symm.trans hs
    exact ⟨s, hs', fun t ht => hInj ⊤ (ht.trans hs'.symm)⟩
  · rintro ⟨s, hs, _⟩
    have hr : z ∈ LinearMap.range (j.appₗ ⊤) := LinearMap.mem_range.mpr
      ⟨s, (Scheme.Modules.Hom.appₗ_apply j ⊤ s).trans hs⟩
    have hk : z ∈ (q.appₗ ⊤).ker := (hRange ⊤) ▸ hr
    exact (Scheme.Modules.Hom.appₗ_apply q ⊤ z).symm.trans (LinearMap.mem_ker.mp hk)

end EPI.SchemeNativeKernelSameInclusionTwoOpens
