import EPIPaperICommonNormalRulingVertical093
import EPIPaperICommonNormalRulingExceptional093

/-! Paper I, Section 2. The two transformations on the same marked disk for all signed divisors. -/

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
/-! The degree on the blow-up centre of the same marked line before twisting. -/
open ProjCoordinates (ground)
attribute [local instance] MvPolynomial.gradedAlgebra overClosed
open Lattice
variable (d : Function.Injective v) (C : Realized K (strict v J))
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} (a : Separated W)
  (σ : R →+* K) (j : Surface (coordinates v) ⟶ Surface W)
  (h : FiberEquation.Over W σ (coordinates v) j)
variable (e : BinaryProj K ≅ C.ideal.subscheme)
  (hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1)
include d h hg

/-- Compute the restriction of every signed relative marked class
to the blow-up centre with the original parameterization. -/
theorem centre_degree (D : Div) :
    LineBundleClass.pullback (e.hom ≫ C.through j) (mk (actualRelativeMarkedWholeLine a D)) =
      mk (binaryLine K (-2 * Kdot D)) := by
  have b : LineBundleClass.pullback j (mk (actualRelativeMarkedWholeLine a D)) = mk (whole d D) :=
    (actual_relative_whole_line_pullback_class a σ j h D).trans
      ((actual_relative_whole_field_class d h.apart D).trans (whole_class d D).symm)
  rw [Realized.through,← LineBundleClass.pullback_comp,← LineBundleClass.pullback_comp,b]
  obtain ⟨g⟩ := signed_on_sextic d C e hg D
  rw [LineBundleClass.pullback_mk,LineBundleClass.pullback_mk,mk_eq_mk_iff]
  exact ⟨g.symm⟩
end

section
/-! The vertical twist for every signed class on the actual exceptional component. -/
open ProjCoordinates (ground)
attribute [local instance] MvPolynomial.gradedAlgebra overClosed
open Lattice
variable (d : Function.Injective v) (C : Realized K (strict v J))
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} (a : Separated W)
  (σ : R →+* K) (j : Surface (coordinates v) ⟶ Surface W)
  [IsClosedImmersion j] (h : FiberEquation.Over W σ (coordinates v) j)
variable (e : BinaryProj K ≅ C.ideal.subscheme)
  (hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1)
include d h hg
open EPIPaperI.OriginalBinaryHomTwistedSections (L)

/-- Simultaneous signed restriction on the second component, via
the morphism defined by the two conormal generators. -/
theorem on_exceptional (b : (Scheme.Modules.pullback e.hom).obj (C.inFamily j) ≅
    Limits.biprod (L K 2) (L K 2)) :
    let g := C.through j
    ∃ (p : (excIdeal g).subscheme ⟶ C.ideal.subscheme)
      (z : (excIdeal g).subscheme ⟶ fibreLine K),
      IsPullback p (excIdeal g).subschemeι g g.ker.blowupToBase ∧
      z ≫ fibreBase K = (p ≫ e.inv) ≫ ground K 1 ∧
      LineBundleClass.pullback (excIdeal g).subschemeι (mk (excMinus g.ker)) =
        LineBundleClass.pullback (p ≫ e.inv) (mk (binaryLine K 2)) *
        LineBundleClass.pullback z (mk (fibreTwist K 1)) ∧
      ∀ D : Div, Nonempty ((Scheme.Modules.pullback (excIdeal g).subschemeι).obj
        (corrected g.ker (actualRelativeMarkedWholeLine a D) (Kdot D)).obj ≅
        (Scheme.Modules.pullback z).obj (fibreTwist K (Kdot D)).obj) := by
  obtain ⟨p,z,s,t,r⟩ := exceptional_maps (C.through j) e b
  exact ⟨p,z,s,t,r,fun D =>
    corrected_vertical _ _ _ s.w e z r _ _ (centre_degree d C a σ j h e hg D)⟩
end

section
/-! The actual line bundle identities hold simultaneously on the same chosen disk. -/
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

/-- Both line bundle identities hold on the same disk for the same
pencil and all signed classes. Retain the exceptional ideal identity
separately for the geometric verification of the ruling. -/
theorem restrictions {S : C.rows → Prop} (r : InDisk v f C (fun R => target C e l Q₀ Q₁ h₀ h₁ R ∧ S R)) :
    ∃ w : Motion K, ¬ sexticLift v f w ∧ Flat (BlowCenter.family (diskMarks v w)) ∧
      ∃ (j : Surface (coordinates v) ⟶ Surface (diskMarks v w))
        (_hj : IsClosedImmersion j),
        FiberEquation.Over (diskMarks v w) PowerSeries.constantCoeff (coordinates v) j ∧
        AtParameter C j (baseScalar (BlowCenter.family (diskMarks v w)) PowerSeries.X) (fun R => target C e l Q₀ Q₁ h₀ h₁ R ∧ S R) ∧
        (∀ D : Div,
          Nonempty ((Scheme.Modules.pullback (oldEmbedding C.ideal j C.cartier)).obj
            (corrected (totalCentre C.ideal j) (actualRelativeMarkedWholeLine (arc_separated v w d) D)
              (Kdot D)).obj ≅ (Lattice.whole d (D + (2 * Kdot D) • canonical)).obj)) ∧
        let g := C.through j
        ∃ (p : (excIdeal g).subscheme ⟶ C.ideal.subscheme)
          (z : (excIdeal g).subscheme ⟶ fibreLine K),
          IsPullback p (excIdeal g).subschemeι g g.ker.blowupToBase ∧
          z ≫ fibreBase K = (p ≫ e.inv) ≫ ground K 1 ∧
          LineBundleClass.pullback (excIdeal g).subschemeι (mk (excMinus g.ker)) =
            LineBundleClass.pullback (p ≫ e.inv) (mk (binaryLine K 2)) *
            LineBundleClass.pullback z (mk (fibreTwist K 1)) ∧
          ∀ D : Div, Nonempty ((Scheme.Modules.pullback (excIdeal g).subschemeι).obj
            (corrected g.ker (actualRelativeMarkedWholeLine (arc_separated v w d) D) (Kdot D)).obj ≅
            (Scheme.Modules.pullback z).obj (fibreTwist K (Kdot D)).obj) := by
  obtain ⟨w,hw,p,j,hj,h,m,x⟩ := old_on_disk d C r
  obtain ⟨b⟩ := positive_at_parameter C j e l Q₀ Q₁ h₀ h₁ (P:=S) m
  exact ⟨w,hw,p,j,hj,h,m,x,on_exceptional d C _ _ j h e hg b⟩
end

end
end EPI.Incidence.Coble.NormalPencil
