import BiranIINativeClusterOfficialPairStrictProduct
import BiranIIFiniteIdealSheafOpenCover

/-! Actual own marked centre on the official blowup of the entire
finite marked ideal. The given affine open removes the foreign
centres; its own pair and original total/strict transform product
are proved on that same actual inverse image, not a new blowup. -/
namespace BiranII.NativeClusterOfficialOwnPairProduct
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open BiranII.NativeClusterOfficialPairStrictProduct
open BiranII.FiniteIdealSheafOpenCover
open EPI.Incidence.Coble.BlowCenter (sheaf place contract square reesIso)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_cluster_official_own_pair_product
    {A : Type u} [CommRing A] [IsDomain A]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {ι : Type w} [Finite ι]
    (K : ι → Y.IdealSheafData) (D : Y.IdealSheafData) (b : ι)
    (w : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion w]
    (r g : A) (hr : r ≠ 0) (hg : g ≠ 0)
    (hReg : ∀ x : A, g*x ∈ Ideal.span ({r} : Set A) → x ∈ Ideal.span ({r} : Set A))
    (hPair : sheaf (seamPairIdeal g r) = (⨅ x, K x).comap w)
    (hD : D.comap w = principal r)
    (hForeign : ∀ x, x ≠ b → (K x).comap w = ⊤) :
    let I : Y.IdealSheafData := ⨅ x, K x
    let q := place (seamPairIdeal g r) I w hPair
    let β := I.blowupToBase
    let S := (I.blowupMap D.subschemeι).ker
    IsOpenImmersion q ∧ Set.range q = β ⁻¹' Set.range w ∧
      (D.comap β).comap q = (S * (K b).comap β).comap q ∧
      (∀ x, x ≠ b → ((K x).comap β).comap q = ⊤) := by
  classical
  intro I q β S
  let J := seamPairIdeal g r
  have hProd := actual_native_cluster_pair_official_strict_total_product I D w r g
    hr hg hReg hPair hD
  have hOwn : I.comap w = (K b).comap w := by
    have hInf : I.comap w = ⨅ x : ι, (K x).comap w := by
      change (⨅ x : ι, K x).comap w = _
      simpa only [top_inf_eq,comap_top] using
        finite_idealSheaf_open_comap_inf w (⊤ : Y.IdealSheafData) K
    rw [hInf]
    apply le_antisymm (iInf_le _ b)
    apply le_iInf
    intro x
    by_cases hxb : x = b
    · subst x
      exact le_rfl
    · rw [hForeign x hxb]
      exact le_top
  have hq : q ≫ β = EPI.Incidence.Coble.BlowCenter.contract J ≫ w :=
    (square J I w hPair).w.symm
  have hRead (L : Y.IdealSheafData) :
      (L.comap β).comap q =
        (L.comap w).comap (EPI.Incidence.Coble.BlowCenter.contract J) :=
    (comap_comp L q β).symm.trans
      ((congrArg (fun z => L.comap z) hq).trans
        (comap_comp L (EPI.Incidence.Coble.BlowCenter.contract J) w))
  have hE : (I.comap β).comap q = ((K b).comap β).comap q :=
    (hRead I).trans
      ((congrArg (fun L : (Spec (CommRingCat.of A)).IdealSheafData =>
        L.comap (EPI.Incidence.Coble.BlowCenter.contract J)) hOwn).trans
          (hRead (K b)).symm)
  have hF (x : ι) (hxb : x ≠ b) :
      ((K x).comap β).comap q = ⊤ := by
    rw [hRead,hForeign x hxb,comap_top]
  have hFinal : (D.comap β).comap q = (S * (K b).comap β).comap q :=
    hProd.2.2.trans ((comap_mul S (I.comap β) q).trans
      ((congrArg (fun L => S.comap q * L) hE).trans
        (comap_mul S ((K b).comap β) q).symm))
  exact ⟨hProd.1,hProd.2.1,hFinal,hF⟩

end
end BiranII.NativeClusterOfficialOwnPairProduct
