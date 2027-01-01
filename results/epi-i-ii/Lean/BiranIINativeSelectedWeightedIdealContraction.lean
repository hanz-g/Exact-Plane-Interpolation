import BiranIINativeReesIdealContraction
import BiranIINativeOpenIdealContraction
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! Global schematic contraction of the actual weighted ideal on a
genuine marked Rees cover with actual off-center identity. Both local
ideal comparisons are exact ideals, not supports or abstract modules. -/
namespace BiranII.NativeSelectedWeightedIdealContraction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open Scheme.IdealSheafData BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeReesIdealContraction BiranII.NativeOpenIdealContraction
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_selected_weighted_ideal_contraction
    {X Y : Scheme.{u}} (p : X ⟶ Y) [QuasiCompact p] (H : X.IdealSheafData) (K : Y.IdealSheafData)
    (W : Y.Opens) (off : W.toScheme ⟶ X) (HO : IsPullback (𝟙 W.toScheme) off W.ι p)
    (hHW : H.comap off = ⊤) (hKW : K.comap W.ι = ⊤)
    {ι : Type v} (A : ι → CommRingCat.{u}) (J : ∀ i, Ideal (A i))
    (x : ∀ i, Fin 2 → A i) (hx : ∀ i j, x i j ∈ J i)
    (hxJ : ∀ i, Ideal.span (Set.range (x i)) = J i)
    (hJ : ∀ i, Ideal.span ({x i 0,x i 1} : Set (A i)) = J i)
    (ha0 : ∀ i, x i 0 ∈ (A i)⁰) (hb0 : ∀ i, x i 1 ∈ (A i)⁰)
    (hbar : ∀ i, Ideal.Quotient.mk (Ideal.span ({x i 0} : Set (A i))) (x i 1) ∈
      ((A i) ⧸ Ideal.span ({x i 0} : Set (A i)))⁰)
    (u : ∀ i, Spec (A i) ⟶ Y) [∀ i, IsOpenImmersion (u i)]
    (l : ∀ i, Proj (grade (J i)) ⟶ X)
    (HC : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p)
    (hCov : W ⊔ (⨆ i, (u i).opensRange) = ⊤)
    (n : ι → ℕ)
    (hH : ∀ i, H.comap (l i) = firstNativeExceptionalIdealSheaf (J i) ^ n i)
    (hK : ∀ i, K.comap (u i) = ofIdealTop (((J i) ^ n i).map (Scheme.ΓSpecIso (A i)).inv.hom)) :
    H.map p = K := by
  let Z : Option ι → Scheme.{u} := fun i => match i with
    | none => W.toScheme
    | some j => Spec (A j)
  let v : ∀ i, Z i ⟶ Y := fun i => match i with
    | none => W.ι
    | some j => u j
  let _ : ∀ i, IsOpenImmersion (v i) := by
    intro i
    cases i with
    | none => exact inferInstanceAs (IsOpenImmersion W.ι)
    | some j => exact inferInstanceAs (IsOpenImmersion (u j))
  have hs : (⨆ i, (v i).opensRange) = W ⊔ (⨆ i, (u i).opensRange) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      cases i with
      | none => change W.ι.opensRange ≤ _; rw [Scheme.Opens.opensRange_ι]; exact le_sup_left
      | some i => exact (le_iSup (fun j => (u j).opensRange) i).trans le_sup_right
    · apply sup_le
      · have hh := le_iSup (fun i => (v i).opensRange) none
        change W.ι.opensRange ≤ _ at hh
        simpa only [Scheme.Opens.opensRange_ι] using hh
      · apply iSup_le
        intro i
        exact le_iSup (fun i => (v i).opensRange) (some i)
  apply ext_of_comap_iSup_opensRange_eq_top v (hs.trans hCov)
  intro i
  cases i with
  | none =>
    change (H.map p).comap W.ι = K.comap W.ι
    rw [actual_native_ideal_map_cartesian_open p (𝟙 W.toScheme) W.ι off HO H,hHW,hKW,
      Scheme.IdealSheafData.map_top]
  | some i =>
    change (H.map p).comap (u i) = K.comap (u i)
    rw [actual_native_ideal_map_cartesian_open p _ (u i) (l i) (HC i) H,hH i,hK i]
    exact actual_native_rees_ideal_contraction (J i) (hx i 0) (hx i 1) (hJ i)
      (ha0 i) (hb0 i) (hbar i) (x i) (hx i) (hxJ i) (n i)

end
end BiranII.NativeSelectedWeightedIdealContraction
