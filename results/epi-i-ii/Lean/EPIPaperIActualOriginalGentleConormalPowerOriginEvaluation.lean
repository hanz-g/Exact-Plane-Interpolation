import EPIPaperIActualOriginalGentleConormalPowerOriginCentralNonzero
import EPIPaperICommonGermUnmarked
import EPIPullVanishing
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-! Every integral conormal power of exponent at least two evaluates surjectively at the same actual relative Cartier origin, obtained from the original primitive section. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped AlgebraicGeometry TensorProduct
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativePushforwardGlobalSectionsCokernel
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

attribute [local instance] CurveEuler.groundOver
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleJoin special)
open EPI.Incidence.Coble.Thickness (SmoothingData)

open EPI.Incidence.Coble.OldNodes (star)

variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

private theorem native_trait_origin_evaluation_surjective
    (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (PowerSeries k))) (O : Spec (.of (PowerSeries k)) ⟶ X)
    (hO : O ≫ p = 𝟙 _)
    (P : InvertibleSheaf X)
    (x : (Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : X.Opens)))
    (hx : let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k)))
      c.pullbackSections ((Scheme.Modules.pullback O).obj P.obj) ⊤
        (O.pullbackSections P.obj ⊤ x) ≠ 0) :
    Function.Surjective (O.pullbackSections P.obj ⊤) ∧
      ((Scheme.Modules.pullback O).obj P.obj).nonvanishingLocus
        (O.pullbackSections P.obj ⊤ x) = ⊤ := by
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k)))
  let B : InvertibleSheaf (Spec (.of (PowerSeries k))) := (InvertibleSheaf.pullback O).obj P
  let Bc : InvertibleSheaf (Spec (.of k)) := (InvertibleSheaf.pullback c).obj B
  let xO : Γ(B.obj,⊤) := O.pullbackSections P.obj ⊤ x
  let xc : Γ(Bc.obj,⊤) := c.pullbackSections B.obj ⊤ xO
  have hxc : xc ≠ 0 := hx
  have hNonempty : Bc.obj.nonvanishingLocus xc ≠ ⊥ := by
    intro h
    exact hxc ((Scheme.Modules.nonvanishingLocus_eq_bot_iff xc).mp h)
  obtain ⟨u,hu⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hNonempty
  have hu' : u ∈ c ⁻¹ᵁ B.obj.nonvanishingLocus xO := by
    rw [← c.nonvanishingLocus_pullbackSections xO]
    exact hu
  have hcu : c u = IsLocalRing.closedPoint (PowerSeries k) := by
    rw [show u = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
    exact EPI.Incidence.Coble.TwoWeights.Branch.centre_image (S := k)
  have hClosed : IsLocalRing.closedPoint (PowerSeries k) ∈ B.obj.nonvanishingLocus xO := by
    rw [← hcu]
    exact hu'
  have hTop : B.obj.nonvanishingLocus xO = ⊤ := IsLocalRing.closed_point_mem_iff.mp hClosed
  have hComp : p.appTop ≫ O.appTop = 𝟙 _ :=
    (Scheme.Hom.comp_appTop O p).symm.trans
      ((congrArg Scheme.Hom.appTop hO).trans Scheme.Hom.id_appTop)
  refine ⟨?_,hTop⟩
  intro y
  obtain ⟨r,hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (M := B.obj) hTop.ge y
  refine ⟨p.appTop r • x,?_⟩
  change Hartogs.pullTop O P.obj (p.appTop r • x) = y
  rw [Hartogs.pullTop_smul]
  have hread : O.appTop (p.appTop r) = r := ConcreteCategory.congr_hom hComp r
  rw [hread]
  exact hr

theorem actual_original_gentle_conormal_power_origin_evaluation_surjective
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    let D := gentleStrict V t
    let M := actualOriginalGentleConormalBundle a h
    let j := actualGentleCentralToTotal V t
    let p := baseMap D (diskMap V t)
    ∃ z : (Scheme.Modules.presheaf M.obj).obj (Opposite.op (⊤ : D.subscheme.Opens)),
      j.pullbackSections M.obj ⊤ z ≠ 0 ∧
      let I := M.zeroIdealSheaf z
      IsIso (I.subschemeι ≫ p) ∧
      ∃ hI : I.IsRelativeEffectiveCartier p,
        mk hI.isEffectiveCartier.toInvertibleSheaf = (mk M)⁻¹ ∧
        ∃ O : Spec (.of (PowerSeries K)) ⟶ D.subscheme,
          O ≫ p = 𝟙 _ ∧ O.ker = I ∧
          ∀ n : ℕ, 0 < n →
            let P : InvertibleSheaf D.subscheme := M.objTensorPow (n+1)
            let B : InvertibleSheaf (Spec (.of (PowerSeries K))) := (InvertibleSheaf.pullback O).obj P
            Function.Surjective (O.pullbackSections P.obj ⊤) ∧
            ∃ x : (Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : D.subscheme.Opens)),
              @Scheme.Modules.nonvanishingLocus (Spec (.of (PowerSeries K))) B.obj B.property
                ⊤ (O.pullbackSections P.obj ⊤ x) = ⊤ ∧
              (I.comap j).subschemeι.pullbackSections
                ((Scheme.Modules.pullback j).obj P.obj) ⊤ (j.pullbackSections P.obj ⊤ x) ≠ 0 := by
  intro D M j p
  obtain ⟨z,hz,hf,hI,hClass,_,_,_⟩ :=
    actual_original_gentle_conormal_relative_origin_divisor o m g hμ d N hi hs he data
  let I := M.zeroIdealSheaf z
  let f₀ := I.subschemeι ≫ p
  let _ : IsIso f₀ := hf
  let O := inv f₀ ≫ I.subschemeι
  have hO : O ≫ p = 𝟙 _ := by
    change (inv f₀ ≫ I.subschemeι) ≫ p = _
    rw [Category.assoc,show I.subschemeι ≫ p = f₀ from rfl,IsIso.inv_hom_id]
  have hk : O.ker = I :=
    (Scheme.Hom.ker_comp_of_isIso (inv f₀) I.subschemeι).trans I.ker_subschemeι
  refine ⟨z,hz,hf,hI,hClass,O,hO,hk,?_⟩
  intro n hn
  let F := gentleStrict V t ⊔ SpecialUnion.special V t
  let _ : F.subscheme.Over (Spec (.of K)) :=
    ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  let P := M.objTensorPow (n+1)
  let A := (Scheme.Modules.pullback j).obj P.obj
  let J := I.comap j
  let r₀ := J.subschemeι ≫ F.subscheme ↘ Spec (.of K)
  let a₀ := subschemeMap J I j (I.le_map_comap j)
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    CurveEuler.central_square (e := rfl) data.central D
  have H₀ : IsPullback a₀ r₀ f₀ c := I.isPullback_subschemeMap_comap p H
  obtain ⟨y,hy⟩ := actual_original_gentle_conormal_power_origin_central_nonzero
    o m g hμ d N hi hs he data z hI hClass n hn
  obtain ⟨_,_,_,_,E,hread⟩ := actual_original_gentle_conormal_power_integral_residue_iso
    o m g hμ d N hi hs he data (n+1) (by omega)
  obtain ⟨q,hq⟩ := E.surjective y
  obtain ⟨x,hx⟩ := Submodule.mkQ_surjective _ q
  have hLift : j.pullbackSections P.obj ⊤ x = y := (hread x).symm.trans
    ((congrArg E hx).trans hq)
  have hJnonzero : J.subschemeι.pullbackSections A ⊤ (j.pullbackSections P.obj ⊤ x) ≠ 0 := by
    rw [hLift]
    exact hy
  have hComposed : (J.subschemeι ≫ j).pullbackSections P.obj ⊤ x ≠ 0 :=
    fun hzero => hJnonzero ((Hartogs.comp_zero J.subschemeι j rfl P.obj x).mpr hzero)
  have hInv : f₀ ≫ O = I.subschemeι := by
    change f₀ ≫ inv f₀ ≫ I.subschemeι = _
    rw [IsIso.hom_inv_id_assoc]
  have hFact : r₀ ≫ (c ≫ O) = J.subschemeι ≫ j := calc
    _ = (r₀ ≫ c) ≫ O := (Category.assoc r₀ c O).symm
    _ = (a₀ ≫ f₀) ≫ O := congrArg (fun f => f ≫ O) H₀.w.symm
    _ = a₀ ≫ I.subschemeι := by rw [Category.assoc,hInv]
    _ = _ := subschemeMap_subschemeι J I j (I.le_map_comap j)
  have hNonzero : c.pullbackSections ((Scheme.Modules.pullback O).obj P.obj) ⊤
      (O.pullbackSections P.obj ⊤ x) ≠ 0 := by
    intro h
    have hz' : (c ≫ O).pullbackSections P.obj ⊤ x = 0 :=
      (Hartogs.comp_zero c O rfl P.obj x).mp h
    have hz'' : r₀.pullbackSections ((Scheme.Modules.pullback (c ≫ O)).obj P.obj) ⊤
        ((c ≫ O).pullbackSections P.obj ⊤ x) = 0 := by
      rw [hz']
      exact (r₀.pullbackSections _ ⊤).map_zero
    exact hComposed ((Hartogs.comp_zero r₀ (c ≫ O) hFact P.obj x).mp hz'')
  obtain ⟨hEval,hGen⟩ := native_trait_origin_evaluation_surjective K p O hO P x hNonzero
  exact ⟨hEval,x,hGen,hJnonzero⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
