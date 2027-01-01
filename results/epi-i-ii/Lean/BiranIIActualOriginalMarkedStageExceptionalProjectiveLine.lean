import BiranIINativeOfficialOrdinaryMarkedExceptionalPrime
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic

/-! Each literal exceptional Cartier subscheme of the original finite
marked blowup is the projective line over the original coefficient
field, not merely over an isomorphic but uncalibrated quotient ring.
The native ground map is retained by the actual two Cartesian squares. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open BiranII.NativeOfficialOrdinaryMarkedExceptionalPrime
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_marked_stage_exceptional_projective_line
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
    {ι : Type w} [Fintype ι] (m : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (j : ι) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    let E := (m j).ker.comap β
    E.IsEffectiveCartier ∧
      ∃ e : E.subscheme ≅ projectiveLine k,
        e.hom ≫ (projectiveLine k ↘ Spec (.of k)) =
          E.subschemeι ≫ (β ≫ π) := by
  classical
  intro I β E
  obtain ⟨A,alg,_v,ρ,_hOpen,_hρ,_eQ,eS,_hComp,_he,e,H,hCart,_hInt,_hPrime⟩ :=
    actual_native_official_ordinary_marked_exceptional_prime π m hbase distinct j
  let _ : Algebra k A := alg
  let S := A ⧸ RingHom.ker ρ.toRingHom
  let P := projectiveLine S
  let pS : P ⟶ Spec (.of S) := P ↘ Spec (.of S)
  let pK : projectiveLine k ⟶ Spec (.of k) := projectiveLine k ↘ Spec (.of k)
  let c : P ⟶ projectiveLine k :=
    @projectiveLine.baseChangeProjection k _ S _ (Spec.preimage eS.inv).hom.toAlgebra
  have hBase : IsPullback pS c eS.inv pK :=
    projectiveLine.isPullback_baseChangeProjection_of_spec (R := k) eS.inv
  let _ : IsIso c := hBase.isIso_snd_of_isIso
  have hGround : e.hom ≫ (E.subschemeι ≫ (β ≫ π)) = pS ≫ eS.inv := by
    calc
      e.hom ≫ (E.subschemeι ≫ (β ≫ π)) =
          ((e.hom ≫ E.subschemeι) ≫ β) ≫ π := by simp only [Category.assoc]
      _ = ((pS ≫ eS.inv) ≫ m j) ≫ π :=
        congrArg (fun g => g ≫ π) H.w
      _ = pS ≫ eS.inv := by simp only [Category.assoc,hbase j,Category.comp_id]
  refine ⟨hCart,e.symm ≪≫ asIso c,?_⟩
  change (e.inv ≫ c) ≫ pK = E.subschemeι ≫ (β ≫ π)
  rw [Category.assoc,← hBase.w,← hGround,Iso.inv_hom_id_assoc]

end
end BiranII.JointOrdinary
