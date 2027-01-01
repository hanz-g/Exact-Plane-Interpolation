import EPIPaperIActualNativeConormalPowerRatio
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! An actual local frame near the supplied field-valued point. If z vanishes there while
x₂ and y₃ generate their native powers, the honest local coordinates a=z/e,b=x/e²,c=y/e³
have evaluation a=0 and b,c nonzero in the actual residue field map. No arbitrary local
coefficient or new point is chosen. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
universe u
variable {D : Scheme.{u}} {F : Type u} [Field F]

private theorem native_field_local_eval_zero_iff
    (q : Spec (.of F) ⟶ D) (W : D.Opens) (hW : ⊤ ≤ q ⁻¹ᵁ W) (s : Γ(D,W)) :
    (Scheme.ΓSpecIso (.of F)).hom (q.appLE W ⊤ hW s) = 0 ↔
      q (IsLocalRing.closedPoint F) ∉ D.basicOpen s := by
  let k := IsLocalRing.closedPoint F
  let _ : Subsingleton ↥(Spec (.of F)) := inferInstanceAs (Subsingleton (PrimeSpectrum F))
  have hConst (y : ↥(Spec (.of F))) : q y = q k := congrArg (fun a : ↥(Spec (.of F)) => q a) (Subsingleton.elim _ _)
  constructor
  · intro hz hmem
    have hPullZero : q.appLE W ⊤ hW s = 0 :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).hom).injective
        (hz.trans (map_zero (Scheme.ΓSpecIso (.of F)).hom.hom).symm)
    have hpt : k ∈ (Spec (.of F)).basicOpen (q.appLE W ⊤ hW s) := by
      rw [Scheme.basicOpen_appLE]
      exact ⟨TopologicalSpace.Opens.mem_top k,hmem⟩
    rw [hPullZero,Scheme.basicOpen_zero] at hpt
    change k ∈ (∅ : Set ↥(Spec (.of F))) at hpt
    exact hpt
  · intro hNot
    have hBot := q.basicOpen_appLE_eq_bot hConst hW hNot
    have hPullZero := (AlgebraicGeometry.basicOpen_eq_bot_iff _).mp hBot
    exact (congrArg (fun s : Γ(Spec (.of F),⊤) => (Scheme.ΓSpecIso (.of F)).hom s) hPullZero).trans
      (map_zero (Scheme.ΓSpecIso (.of F)).hom.hom)

theorem actual_native_conormal_local_frame_at_field_point
    (q : Spec (.of F) ⟶ D) (M : InvertibleSheaf D) (z : Γ(M.obj,⊤))
    (x : Γ((M.objTensorPow 2).obj,⊤)) (y : Γ((M.objTensorPow 3).obj,⊤))
    (hZ : q (IsLocalRing.closedPoint F) ∉ M.obj.nonvanishingLocus z)
    (hX : q (IsLocalRing.closedPoint F) ∈ (M.objTensorPow 2).obj.nonvanishingLocus x)
    (hY : q (IsLocalRing.closedPoint F) ∈ (M.objTensorPow 3).obj.nonvanishingLocus y) :
    ∃ (W : D.Opens) (hW : ⊤ ≤ q ⁻¹ᵁ W) (e : Γ(M.obj,W)),
      M.obj.nonvanishingLocus e = W ∧
      ∃ (a b c : Γ(D,W)),
        a • e = M.obj.presheaf.map W.leTop.op z ∧
        b • tensorPowSection e 2 = (M.objTensorPow 2).obj.presheaf.map W.leTop.op x ∧
        c • tensorPowSection e 3 = (M.objTensorPow 3).obj.presheaf.map W.leTop.op y ∧
        let ε : Γ(D,W) →+* F := (q.appLE W ⊤ hW ≫ (Scheme.ΓSpecIso (.of F)).hom).hom
        ε a = 0 ∧ ε b ≠ 0 ∧ ε c ≠ 0 := by
  let k := IsLocalRing.closedPoint F
  obtain ⟨W,tr,hξW⟩ := Scheme.Modules.exists_mem_trivialization M.obj (q k)
  let e := Scheme.Modules.trivializationGenerator M.obj tr
  have he : M.obj.nonvanishingLocus e = W :=
    Scheme.Modules.nonvanishingLocus_trivializationGenerator tr
  let _ : Subsingleton ↥(Spec (.of F)) := inferInstanceAs (Subsingleton (PrimeSpectrum F))
  have hW : ⊤ ≤ q ⁻¹ᵁ W := by
    intro j _
    change q j ∈ W
    exact (Subsingleton.elim j k).symm ▸ hξW
  obtain ⟨a,ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he.ge
    (M.obj.presheaf.map W.leTop.op z)
  have he₂ : (M.objTensorPow 2).obj.nonvanishingLocus (tensorPowSection e 2) = W :=
    (Scheme.Modules.nonvanishingLocus_tensorPowSection e (by decide : 0 < (2 : ℕ))).trans he
  have he₃ : (M.objTensorPow 3).obj.nonvanishingLocus (tensorPowSection e 3) = W :=
    (Scheme.Modules.nonvanishingLocus_tensorPowSection e (by decide : 0 < (3 : ℕ))).trans he
  obtain ⟨b,hb⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he₂.ge
    ((M.objTensorPow 2).obj.presheaf.map W.leTop.op x)
  obtain ⟨c,hc⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he₃.ge
    ((M.objTensorPow 3).obj.presheaf.map W.leTop.op y)
  have hBasicA := Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus W.leTop z he.ge ha
  have hBasicB := Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus W.leTop x he₂.ge hb
  have hBasicC := Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus W.leTop y he₃.ge hc
  have haZ : q k ∉ D.basicOpen a := by
    intro hm
    rw [hBasicA] at hm
    exact hZ hm.2
  have hbX : q k ∈ D.basicOpen b := by
    rw [hBasicB]
    exact ⟨hξW,hX⟩
  have hcY : q k ∈ D.basicOpen c := by
    rw [hBasicC]
    exact ⟨hξW,hY⟩
  refine ⟨W,hW,e,he,a,b,c,ha,hb,hc,?_⟩
  exact ⟨(native_field_local_eval_zero_iff q W hW a).2 haZ,
    fun h => (native_field_local_eval_zero_iff q W hW b).1 h hbX,
    fun h => (native_field_local_eval_zero_iff q W hW c).1 h hcY⟩

end
end EPI.NativeConormalRatio
