import EPIPaperIActualOriginalGentleComponentNodes
import EPIPaperIActualOriginalGentleCentralDetection
import EPIPaperIActualOriginalGentleComponentZeros
import EPIPullVanishing
import EPIPaperISectionCurveTest

/-! A primitive actual gentle conormal section is nonzero on both central components and at both original seams. Its old zero scheme is one rational point away from the seams. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal special gentlePiece gentleBridge)
open EPI.Incidence.Coble.Thickness (diskMap)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]

variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}

variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

open EPI.Incidence.Coble.OldNodes (CopiesOf inj star)
open EPI.Incidence.Coble.ModifiedCentre (seam)

theorem actual_original_gentle_primitive_component_zeros
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (c : Thickness.Family (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t))
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
    (hz : (actualGentleCentralToTotal V t).pullbackSections
      (actualOriginalGentleConormalBundle a h).obj ⊤ z ≠ 0) :
    let M := actualOriginalGentleConormalBundle a h
    let Lo := (InvertibleSheaf.pullback (actualOriginalGentleOldComponent o)).obj M
    let Lb := (InvertibleSheaf.pullback (actualOriginalGentleBridgeComponent g)).obj M
    let zo := (actualOriginalGentleOldComponent o).pullbackSections M.obj ⊤ z
    let zb := (actualOriginalGentleBridgeComponent g).pullbackSections M.obj ⊤ z
    ∃ l : Bool → (SpecOf K ⟶ ProjCoordinates.space K 1),
      ∃ r : Bool → (SpecOf K ⟶ (FiberEquation.center V).subscheme),
        (∀ b, l b ≫ actualOriginalGentleOldComponent o =
          r b ≫ actualOriginalGentleBridgeComponent g) ∧
        (∀ b, (l b ≫ actualOriginalGentleOldComponent o) ≫ (gentleStrict V t).subschemeι =
          OldNodes.slow V h.apart b ≫ seam a h) ∧
        Function.Injective (fun b => l b (star K)) ∧ zo ≠ 0 ∧ zb ≠ 0 ∧
        (∀ b, (l b).pullbackSections Lo.obj ⊤ zo ≠ 0) ∧
        (∀ b, (r b).pullbackSections Lb.obj ⊤ zb ≠ 0) ∧
        IsIso ((Lo.zeroIdealSheaf zo).subschemeι ≫ ProjCoordinates.ground K 1) ∧
        Lb.zeroIdealSheaf zb = ⊤ := by
  intro M Lo Lb zo zb
  let j := actualGentleCentralToTotal V t
  let jₒ := actualOriginalGentleOldComponent o
  let jᵦ := actualOriginalGentleBridgeComponent g
  let z₀ := j.pullbackSections M.obj ⊤ z
  obtain ⟨ho,hb,_,_,_⟩ := actual_original_gentle_central_factors o g
  obtain ⟨l,r,he,hl,hinj⟩ := actual_original_gentle_component_nodes o g
  have hdetect (hₒ : zo = 0) (hᵦ : zb = 0) : False :=
    hz (actual_original_gentle_central_section_detection o g z₀
      ((Hartogs.comp_zero (actualGentleCentralOld o) j ho M.obj z).mpr hₒ)
      ((Hartogs.comp_zero (actualGentleCentralBridge o g) j hb M.obj z).mpr hᵦ))
  have htest (b : Bool) : (l b).pullbackSections Lo.obj ⊤ zo = 0 ↔
      (r b).pullbackSections Lb.obj ⊤ zb = 0 :=
    (Hartogs.comp_zero (l b) jₒ (he b) M.obj z).trans
      (Hartogs.comp_zero (r b) jᵦ rfl M.obj z).symm
  have hbNZ : zb ≠ 0 := by
    intro hb0
    have hoNZ : zo ≠ 0 := fun hₒ => hdetect hₒ hb0
    let I := Lo.zeroIdealSheaf zo
    have : IsIso (I.subschemeι ≫ ProjCoordinates.ground K 1) :=
      actual_original_gentle_old_section_zero_is_rational_point o zo hoNZ
    have hk (b : Bool) : I ≤ (l b).ker := by
      apply (SectionCurve.le_kernel I (l b)).mp
      apply (SectionCurve.zero_test Lo zo (l b)).mpr
      apply (htest b).mpr
      rw [hb0]
      exact ((r b).pullbackSections _ ⊤).map_zero
    let y (b : Bool) := IsClosedImmersion.lift I.subschemeι (l b)
      (I.ker_subschemeι.le.trans (hk b))
    have hy (b : Bool) : y b ≫ I.subschemeι = l b := IsClosedImmersion.lift_fac _ _ _
    have hv : y false (star K) = y true (star K) :=
      (I.subschemeι ≫ ProjCoordinates.ground K 1).isClosedEmbedding.injective (Subsingleton.elim _ _)
    have ht (b : Bool) : l b (star K) = I.subschemeι (y b (star K)) :=
      congrArg (fun z' : SpecOf K ⟶ ProjCoordinates.space K 1 => z' (star K)) (hy b).symm
    exact Bool.false_ne_true (hinj ((ht false).trans ((congrArg
      (fun x : I.subscheme => I.subschemeι x) hv).trans (ht true).symm)))
  have htop : Lb.zeroIdealSheaf zb = ⊤ :=
    actual_original_gentle_bridge_section_zero_ideal_top o m g c zb hbNZ
  have hrNZ (b : Bool) : (r b).pullbackSections Lb.obj ⊤ zb ≠ 0 := by
    intro hb0
    have hker := (SectionCurve.le_kernel (Lb.zeroIdealSheaf zb) (r b)).mp
      ((SectionCurve.zero_test Lb zb (r b)).mpr hb0)
    rw [htop] at hker
    have hEmpty := (Scheme.Hom.ker_eq_top_iff_isEmpty (r b)).mp (top_unique hker)
    exact hEmpty.false (star K)
  have hlNZ (b : Bool) : (l b).pullbackSections Lo.obj ⊤ zo ≠ 0 :=
    fun h₀ => hrNZ b ((htest b).mp h₀)
  have hoNZ : zo ≠ 0 := by
    intro h₀
    apply hlNZ false
    rw [h₀]
    exact ((l false).pullbackSections _ ⊤).map_zero
  exact ⟨l,r,he,hl,hinj,hoNZ,hbNZ,hlNZ,hrNZ,
    actual_original_gentle_old_section_zero_is_rational_point o zo hoNZ,htop⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
