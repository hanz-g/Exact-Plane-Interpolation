import EPIPaperISexticOriginalCobleDVRSecondGenericFibre
import EPIPaperISexticOriginalCobleDVRSecondGlobalCompact
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingTargetFrames
import EPIActualNativeLinearHomFrame
import EPIActualNativeLinearHomGlobalSections
import EPIActualNativeGlobalDenominator

/-! Generic-open restriction of the original extending Hom is injective
and every actual generic-open morphism has a global numerator after
a power of the genuine τ. No dimension or finite generation of W is
used. The open is the true coefficient-fraction-ring pullback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPI.ActualNativeDenseFrame EPI.ActualNativeGlobalDenominator
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev V := originalCobleDVRSecondGenericOpen K v
private abbrev r := originalCobleDVRSecondGlobalParameter K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q

private theorem original_extending_Hom_has_frames (d q t : ℕ) :
    HasNativeCofinalFrames (nativeLinearHomModuleSheaf (A K v t) (B K v d q)) :=
  nativeLinearHom_hasNativeCofinalFrames _ _
    (originalCobleDVRSecondExtendingSource_hasNativeCofinalFrames K v t)
    (originalCobleDVRSecondExtendingTarget_hasNativeCofinalFrames K v d q)

theorem originalCoble_extending_Hom_genericRestriction_injective (d q t : ℕ) :
    Function.Injective (fun a : A K v t ⟶ B K v d q => (restrictFunctor (V K v).ι).map a) := by
  let _ : IsIntegral (X K v) := originalCobleDVRSecondGlobalRees_isIntegral K v
  let P (D : (X K v).Opens) : Prop := ∀ h : D ≤ ⊤,
    Function.Injective ((nativeLinearHomModuleSheaf (A K v t) (B K v d q)).presheaf.map (homOfLE h).op)
  have hP : P (⊤ ⊓ V K v) := fun _ =>
    restriction_injective_to_dense_open _ (original_extending_Hom_has_frames K v d q t) (V K v) ⊤
      (originalCobleDVRSecond_generic_open_nonempty K v)
  have hI := (show P (V K v) from (top_inf_eq (V K v)) ▸ hP) le_top
  let E := nativeGlobalLinearHomSectionsEquiv (A K v t) (B K v d q)
  let C := nativeLinearHomModuleSectionsEquiv (A K v t) (B K v d q) (V K v)
  intro a b h
  apply E.injective
  apply hI
  apply C.injective
  exact (nativeGlobalLinearHomSectionsEquiv_restrict (A K v t) (B K v d q) a (V K v)).trans
    (h.trans (nativeGlobalLinearHomSectionsEquiv_restrict (A K v t) (B K v d q) b (V K v)).symm)

theorem originalCoble_extending_Hom_genericRestriction_clears_tau (d q t : ℕ)
    (s : (A K v t).restrict (V K v).ι ⟶ (B K v d q).restrict (V K v).ι) :
    ∃ (n : ℕ) (a : A K v t ⟶ B K v d q),
      (restrictFunctor (V K v).ι).map a =
        s ≫ ((B K v d q).restrict (V K v).ι).globalSectionsSmul
          ((V K v).topIso.inv (((X K v).presheaf.map (V K v).leTop.op (r K v))^n)) := by
  let _ : IsIntegral (X K v) := originalCobleDVRSecondGlobalRees_isIntegral K v
  let _ : CompactSpace (X K v) := originalCobleDVRSecondGlobalRees_compactSpace K v
  let H := nativeLinearHomModuleSheaf (A K v t) (B K v d q)
  let E := nativeGlobalLinearHomSectionsEquiv (A K v t) (B K v d q)
  let C := nativeLinearHomModuleSectionsEquiv (A K v t) (B K v d q) (V K v)
  obtain ⟨n,b,hb⟩ := exists_actual_global_numerator H
    (original_extending_Hom_has_frames K v d q t) (r K v)
    (originalCobleDVRSecond_generic_open_nonempty K v) (C.symm s)
  let a := E.symm b
  have hb' :
      H.presheaf.map (V K v).leTop.op (E a) =
        ((X K v).presheaf.map (V K v).leTop.op (r K v))^n • C.symm s :=
    (congrArg (H.presheaf.map (V K v).leTop.op).hom (E.apply_symm_apply b)).trans hb
  have h := nativeGlobalLinearHomSectionsEquiv_restrict (A K v t) (B K v d q) a (V K v)
  exact ⟨n,a,h.symm.trans (congrArg C hb')⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
