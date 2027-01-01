import EPIPaperICommonNormalLocalPair093
import EPIPaperICommonNormalChartBlowup093

/-! I, Lemma 2.4. One transverse disk for the prescribed pencil and both signed restrictions. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Hartogs ProjectiveMarks TwoWeights ActualSecondGeometry
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! The actual exceptional component is a product over the marked sextic. -/
open EPI.Incidence.Coble.Normal
open ProjCoordinates (ground)
attribute [local instance] MvPolynomial.gradedAlgebra overClosed
variable (C : Realized K (strict v J)) {w : Motion K}
  (j : Surface (coordinates v) ⟶ Surface (diskMarks v w)) [IsClosedImmersion j]
  (h : FiberEquation.Over (diskMarks v w) PowerSeries.constantCoeff (coordinates v) j)
  [Flat (BlowCenter.family (diskMarks v w))]
  (e : BinaryProj K ≅ C.ideal.subscheme)
  (hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1)
include h hg

theorem actual_product {p : (excIdeal (C.through j)).subscheme ⟶ C.ideal.subscheme}
    {z : (excIdeal (C.through j)).subscheme ⟶ fibreLine K}
    (sq : IsPullback p (excIdeal (C.through j)).subschemeι (C.through j)
      (C.through j).ker.blowupToBase)
    (u : z ≫ fibreBase K = (p ≫ e.inv) ≫ ground K 1)
    (a : LineBundleClass.pullback (excIdeal (C.through j)).subschemeι
      (mk (excMinus (C.through j).ker)) =
        LineBundleClass.pullback (p ≫ e.inv) (mk (binaryLine K 2)) *
        LineBundleClass.pullback z (mk (fibreTwist K 1))) :
    IsPullback p z (C.ideal.subscheme ↘ Spec (.of K)) (fibreBase K) := by
  have : IsLocallyNoetherian (Surface (diskMarks v w)) := BlowCenter.noetherian _
  have hi : C.ideal.subschemeι.ker.IsEffectiveCartier := by
    rw [ker_subschemeι]; exact C.cartier
  have hj := special_cartier j (BlowCenter.family (coordinates v))
    (BlowCenter.family (diskMarks v w)) h.square
  refine nested_product C.ideal.subschemeι j sq hi hj z _ ?_
    (LineBundleClass.pullback e.inv (mk (binaryLine K 2))) ?_
  · rw [u,← hg,Category.assoc,Iso.inv_hom_id_assoc]
  · rw [LineBundleClass.pullback_comp]
    exact a
end

section
/-! The normal row and both restrictions in one fixed family. -/
open Transverse EPI.Incidence.Coble.Normal EPI.ExtRow.Thickening
variable {f : EPIOneMarkedRees.R K} (d : Function.Injective v) (C : Realized K (strict v J))
open ProjCoordinates (ground)
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra overClosed
variable (e : BinaryProj K ≅ C.ideal.subscheme)
  (hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1)
  (l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal))
  (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
include hg

/-- One transverse marked disk, the actual parameter on the normal
row, the original strict transform, and the cartesian product on the
exceptional component. The same twist works for every signed divisor. -/
def OnResolvedDisk (d : Function.Injective v) (f : EPIOneMarkedRees.R K)
    (C : Realized K (strict v J)) (S : C.rows → Prop) : Prop :=
    ∃ w : Motion K, ¬ sexticLift v f w ∧ Flat (BlowCenter.family (diskMarks v w)) ∧
      ∃ (j : Surface (coordinates v) ⟶ Surface (diskMarks v w))
        (_hj : IsClosedImmersion j),
        FiberEquation.Over (diskMarks v w) PowerSeries.constantCoeff (coordinates v) j ∧
        AtParameter C j (baseScalar (BlowCenter.family (diskMarks v w)) PowerSeries.X) S ∧
        (∃ a : ((totalCentre C.ideal j).blowupMap j).ker.subscheme ≅ Surface (coordinates v),
          a.inv ≫ ((totalCentre C.ideal j).blowupMap j).ker.subschemeι =
            oldEmbedding C.ideal j C.cartier ∧
          a.hom ≫ j = ((totalCentre C.ideal j).blowupMap j).ker.subschemeι ≫
            (totalCentre C.ideal j).blowupToBase) ∧
        (∀ D : Div,
          Nonempty ((Scheme.Modules.pullback (oldEmbedding C.ideal j C.cartier)).obj
            (corrected (totalCentre C.ideal j) (actualRelativeMarkedWholeLine (arc_separated v w d) D)
              (Kdot D)).obj ≅ (Lattice.whole d (D + (2 * Kdot D) • canonical)).obj)) ∧
        let g := C.through j
        ∃ (p : (excIdeal g).subscheme ⟶ C.ideal.subscheme)
          (z : (excIdeal g).subscheme ⟶ fibreLine K),
          IsPullback p (excIdeal g).subschemeι g g.ker.blowupToBase ∧
          IsPullback p z (C.ideal.subscheme ↘ Spec (.of K)) (fibreBase K) ∧
          ∀ D : Div, Nonempty ((Scheme.Modules.pullback (excIdeal g).subschemeι).obj
            (corrected g.ker (actualRelativeMarkedWholeLine (arc_separated v w d) D) (Kdot D)).obj ≅
            (Scheme.Modules.pullback z).obj (fibreTwist K (Kdot D)).obj)

theorem resolve_disk {S : C.rows → Prop}
    (r : InDisk v f C (fun R => target C e l Q₀ Q₁ h₀ h₁ R ∧ S R)) :
    OnResolvedDisk d f C (fun R => target C e l Q₀ Q₁ h₀ h₁ R ∧ S R) := by
  obtain ⟨w,hw,y,j,hj,h,m,a,p,z,s,t,c,x⟩ := restrictions d C e hg l Q₀ Q₁ h₀ h₁ r
  exact ⟨w,hw,y,j,hj,h,m,old_strict C.ideal j C.cartier,a,p,z,s,actual_product C j h e hg s t c,x⟩
end

section
/-! Paper I, Lemma 2.4 on the marked disk of an arbitrary ten-nodal rational sextic. -/
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice
open EPI.ExtRow EPI.ExtRow.Thickening EPI.PolynomialJet
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjCoordinates (graded ground)
attribute [local instance] overClosed
variable {f : EPIOneMarkedRees.R K}

/-- Lemma 2.4 (normal pencil), including the two simultaneous
restrictions. The parameter, the strict transform and the product
structure are specified by the same marked family. The chosen
isomorphisms of the end terms are independent of the pencil. -/
theorem lemma_2_4 [IsAlgClosed K] (d : Function.Injective v)
    (s : Actual v J f) (p : Prime f) (nodes : ∀ i, SplitPolar (v i) f) :
    ∃ C : Realized K (strict v J), (planeEquiv d J C.section₀).val = f ∧
      IsIntegral C.ideal.subscheme ∧
      (∃ e : Proj (graded K 1) ≅ C.ideal.subscheme,
        e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1) ∧
      ∀ (e : Proj (graded K 1) ≅ C.ideal.subscheme)
        (_hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1),
        ∃ l n : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal),
          ∀ (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
        (_hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
        (_hBasis : LinearIndependent K (fun j : Fin 2 =>
          if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)),
            OnResolvedDisk d f C (fun S =>
              target C e l Q₀ Q₁ h₀ h₁ S ∧ OnActualDual (I:=C.ideal) C.cartier e n Q₀ Q₁ h₀ h₁ S) := by
  obtain ⟨C,k,i,q,b⟩ := disk_pencil d s p nodes
  refine ⟨C,k,i,q,?_⟩
  intro e hg
  obtain ⟨l,n,u⟩ := b e hg
  refine ⟨l,n,?_⟩
  intro Q₀ Q₁ h₀ h₁ cover basis
  exact resolve_disk d C e hg l Q₀ Q₁ h₀ h₁ (u Q₀ Q₁ h₀ h₁ cover basis)
end

end
end EPI.Incidence.Coble.NormalPencil
