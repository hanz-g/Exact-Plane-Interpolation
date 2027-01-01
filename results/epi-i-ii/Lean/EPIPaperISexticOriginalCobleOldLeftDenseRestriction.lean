import EPIPaperISexticOriginalCobleOldLeftOverlapIntegral
import EPIPaperISexticOriginalCobleOldPulledPlaneTwist
import EPIPaperIOriginalX0PulledFrameSubopen

/-! On the actual glued model, restriction from a subopen of the left
image to its intersection with the original puncture is injective
for the native ring and the original pulled twist. Only the left
Rees arm needs integrality. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalX0PulledFrameSubopen
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

attribute [local instance] originalCobleOldLeftEmbedding_isOpenImmersion

private theorem left_restriction_injective_of_eq
    (A B : (OriginalCobleOldLeftReesArm K).Opens)
    (hB : B = A ⊓ originalCobleOldLeftOverlap K) (e : B ⟶ A) :
    Function.Injective ((OriginalCobleOldLeftReesArm K).presheaf.map e.op) := by
  subst B
  have he : e = homOfLE inf_le_left := Subsingleton.elim _ _
  rw [he]
  by_cases hA : Nonempty A
  · exact originalCobleOldLeft_restrict_overlap_injective K A hA
  · intro a b _
    exact (OriginalCobleOldLeftReesArm K).IsSheaf.section_ext
      (fun x hx => (hA ⟨⟨x,hx⟩⟩).elim)

theorem originalCobleOldLeftSections_restrict_puncture_injective
    (V : (OriginalCobleGluedOldArm K).Opens) (hV : V ≤ originalCobleOldLeftImage K) :
    Function.Injective ((OriginalCobleGluedOldArm K).presheaf.map
      (homOfLE (inf_le_left : V ⊓ originalCobleOldDensePuncture K ≤ V)).op) := by
  let Y := OriginalCobleGluedOldArm K
  let L := OriginalCobleOldLeftReesArm K
  let j := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  let V' := V ⊓ originalCobleOldDensePuncture K
  let e : V' ⟶ V := homOfLE inf_le_left
  let p : j ⁻¹ᵁ V' ⟶ j ⁻¹ᵁ V := (Opens.map j.base).map e
  have hA : V ≤ j.opensRange := hV.trans (originalCobleOldLeftEmbedding_range K).ge
  let _ : IsIso (j.app V) := j.isIso_app V hA
  have hB : j ⁻¹ᵁ V' = (j ⁻¹ᵁ V) ⊓ originalCobleOldLeftOverlap K :=
    j.preimage_inf.trans (congrArg (fun W : L.Opens => (j ⁻¹ᵁ V) ⊓ W)
      (originalCobleOldLeftEmbedding_puncture_preimage K))
  have hi : Function.Injective (L.presheaf.map p.op) :=
    left_restriction_injective_of_eq K _ _ hB p
  have hNat (a : Γ(Y,V)) :
      (j.app V').hom ((Y.presheaf.map e.op).hom a) =
        (L.presheaf.map p.op).hom ((j.app V).hom a) :=
    congrArg (fun f : Γ(Y, V) ⟶ Γ(L, j ⁻¹ᵁ V') => f.hom a) (j.naturality e.op)
  intro a b h
  apply (ConcreteCategory.bijective_of_isIso (j.app V)).1
  exact hi ((hNat a).symm.trans ((congrArg (j.app V').hom h).trans (hNat b)))

/-- The actual pulled plane twist inherits restriction injectivity
through the same native X₀ frame on both opens. -/
theorem originalCobleOldPulledTwist_left_restrict_puncture_injective (d : ℕ)
    (V : (OriginalCobleGluedOldArm K).Opens) (hV : V ≤ originalCobleOldLeftImage K) :
    Function.Injective ((originalCobleOldPulledPlaneTwist K (d : ℤ)).presheaf.map
      (homOfLE (inf_le_left : V ⊓ originalCobleOldDensePuncture K ≤ V)).op) := by
  let Y := OriginalCobleGluedOldArm K
  let π := originalCobleGluedOldProjection K
  let M := pulledTwist π d
  let V' := V ⊓ originalCobleOldDensePuncture K
  let e : V' ⟶ V := homOfLE inf_le_left
  let hV' : V' ≤ originalCobleOldLeftImage K := inf_le_left.trans hV
  let w := (M.presheaf.map (homOfLE hV).op) (pulledX₀Frame π d)
  let w' := (M.presheaf.map (homOfLE hV').op) (pulledX₀Frame π d)
  have hW : M.presheaf.map e.op w = w' := by
    have hE : e ≫ homOfLE hV = homOfLE hV' := Subsingleton.elim _ _
    calc
      _ = M.presheaf.map (e ≫ homOfLE hV).op (pulledX₀Frame π d) := by
        rw [op_comp, Functor.map_comp_apply]
      _ = w' := congrArg (fun i : V' ⟶ originalCobleOldLeftImage K =>
        M.presheaf.map i.op (pulledX₀Frame π d)) hE
  have hSame (a : Γ(Y,V)) : M.presheaf.map e.op (a • w) = (Y.presheaf.map e.op).hom a • w' :=
    (M.val.map_smul e.op a w).trans
      (congrArg (fun s : Γ(M,V') => (Y.presheaf.map e.op).hom a • s) hW)
  intro x y h
  obtain ⟨a,ha⟩ := (actual_pulledFrame_smul_bijective π d V hV).2 x
  obtain ⟨b,hb⟩ := (actual_pulledFrame_smul_bijective π d V hV).2 y
  have hRes : (Y.presheaf.map e.op).hom a • w' = (Y.presheaf.map e.op).hom b • w' :=
    (hSame a).symm.trans ((congrArg (M.presheaf.map e.op).hom ha).trans
      (h.trans ((congrArg (M.presheaf.map e.op).hom hb).symm.trans (hSame b))))
  have hAB : a = b := originalCobleOldLeftSections_restrict_puncture_injective K V hV
    ((actual_pulledFrame_smul_bijective π d V' hV').1 hRes)
  exact ha.symm.trans ((congrArg (fun t : Γ(Y,V) => t • w) hAB).trans hb)

end EPIPaperISexticProj.E0AlgebraicSpecialization
