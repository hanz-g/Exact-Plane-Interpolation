import EPIPaperIActualOriginalGentleBridgeConormalDegree
import EPIPaperIRulingFibres
import EPIPaperICutSupport

/-! Actual two original rational seam points, lifted through the two physical components of the same gentle strict curve, with distinct old points. -/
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

theorem actual_original_gentle_component_nodes (o : Old a h) (g : Diagram a h ψ θ) :
    ∃ l : Bool → (SpecOf K ⟶ ProjCoordinates.space K 1),
      ∃ r : Bool → (SpecOf K ⟶ (FiberEquation.center V).subscheme),
        (∀ b, l b ≫ actualOriginalGentleOldComponent o =
          r b ≫ actualOriginalGentleBridgeComponent g) ∧
        (∀ b, (l b ≫ actualOriginalGentleOldComponent o) ≫ (gentleStrict V t).subschemeι =
          OldNodes.slow V h.apart b ≫ seam a h) ∧
        Function.Injective (fun b => l b (star K)) := by
  let J := (gentlePiece a h).ker ⊔ θ.ker
  obtain ⟨q,hq⟩ := g.slow_edges
  let p (b : Bool) : SpecOf K ⟶ (alphaActualSecondCenter V t).blowup :=
    inj K b ≫ q.hom ≫ J.subschemeι
  have hj (b : Bool) : J ≤ (p b).ker := by
    rw [← J.ker_subschemeι]
    have H := Scheme.Hom.le_ker_comp (inj K b ≫ q.hom) J.subschemeι
    simpa only [p,Category.assoc] using H
  have : IsClosedImmersion (gentlePiece a h) := (SpecialUnion.embeddings a h).2
  have : IsClosedImmersion θ := g.gentle.1
  let l (b : Bool) := IsClosedImmersion.lift (gentlePiece a h) (p b) (le_sup_left.trans (hj b))
  let r (b : Bool) := IsClosedImmersion.lift θ (p b) (le_sup_right.trans (hj b))
  have hl (b : Bool) : l b ≫ gentlePiece a h = p b := IsClosedImmersion.lift_fac _ _ _
  have hr (b : Bool) : r b ≫ θ = p b := IsClosedImmersion.lift_fac _ _ _
  have ho (b : Bool) : (l b ≫ actualOriginalGentleOldComponent o) ≫ (gentleStrict V t).subschemeι =
      p b := by
    rw [Category.assoc,actual_original_gentle_old_component_fac,hl]
  have hb (b : Bool) : (r b ≫ actualOriginalGentleBridgeComponent g) ≫ (gentleStrict V t).subschemeι =
      p b := by
    rw [Category.assoc,actual_original_gentle_bridge_component_fac,hr]
  refine ⟨l,r,fun b => (cancel_mono (gentleStrict V t).subschemeι).1
    ((ho b).trans (hb b).symm),fun b => (ho b).trans (hq b),?_⟩
  intro b b' hbb
  have hv (k : Bool) : p k (star K) = gentlePiece a h (l k (star K)) :=
    congrArg (fun i : SpecOf K ⟶ (alphaActualSecondCenter V t).blowup => i (star K)) (hl k).symm
  have hp := (hv b).trans ((congrArg (fun z : ProjCoordinates.space K 1 =>
    gentlePiece a h z) hbb).trans (hv b').symm)
  have hp' : q.hom (inj K b (star K)) = q.hom (inj K b' (star K)) :=
    J.subschemeι.isClosedEmbedding.injective hp
  have hq' := q.hom.isClosedEmbedding.injective hp'
  exact congrArg Sigma.fst ((sigmaι_eq_iff (fun _ : Bool => SpecOf K) b b' _ _).mp hq')

end
end EPI.Incidence.Coble.ActualSecondGeometry
