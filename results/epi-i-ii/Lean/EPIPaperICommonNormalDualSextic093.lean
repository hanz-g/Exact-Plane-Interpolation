import EPIPaperICommonNormalDualUniform093
import EPIPaperICommonNormalPencilConormal093
import EPIPaperICommonNormalPencilSextic093

/-! Paper I, Section 2. The actual sheaf dual of the first-order conormal on every marked
ten-nodal sextic, the Euler maps, and the image of twisted sections. -/

/-! Comparison on the parametrization keeping the entire pair of maps. -/
namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {Y : Scheme.{u}}

variable {X : Scheme.{u}} (D : InvertibleSheaf Y) (e : X ≅ Y)
  {A : X.Modules} (l : A ≅ (Scheme.Modules.pullback e.hom).obj D.obj.dual)

def pullIn (R : LineExtension.Rows D) : A ⟶ (Scheme.Modules.pullback e.hom).obj R.E.dual :=
  l.hom ≫ (Scheme.Modules.pullback e.hom).map (dualIn D R)

def pullOut (R : LineExtension.Rows D) :
    (Scheme.Modules.pullback e.hom).obj R.E.dual ⟶ unitLine X :=
  (Scheme.Modules.pullback e.hom).map (dualOut D R) ≫ (pullbackObjUnitIso e.hom).hom

theorem on_dual :
    ∃ n : A ≅ (Scheme.Modules.pullback e.hom).obj D.obj.dual,
    ∀ R : LineExtension.Rows D,
      let N := onCurve (fromConormal D e) (l ≪≫ leftIdentification D e) (rightIdentification D e) R
      ∃ j : N.E ≅ (Scheme.Modules.pullback e.hom).obj R.E.dual,
        N.i ≫ j.hom = pullIn D e n R ∧ j.hom ≫ pullOut D e R = N.p := by
  let F := Scheme.Modules.pullback e.hom
  let a := l ≪≫ leftIdentification D e
  obtain ⟨b,k⟩ := untwisted_dual D
  refine ⟨a ≪≫ F.mapIso b,fun R => ?_⟩
  obtain ⟨g,x,y⟩ := k R
  refine ⟨F.mapIso g,?_,?_⟩
  · change (a.hom ≫ F.map (D.tensorRightDualEquivalence.functor.map R.i)) ≫ F.map g.hom =
      (a.hom ≫ F.map b.hom) ≫ F.map (dualIn D R)
    erw [Category.assoc,← F.map_comp,x,F.map_comp,Category.assoc]
  · change F.map g.hom ≫ F.map (dualOut D R) ≫ (pullbackObjUnitIso e.hom).hom =
      F.map (D.tensorRightDualEquivalence.functor.map R.p) ≫
        F.map (LineExtension.trivialization D).inv ≫ (pullbackObjUnitIso e.hom).hom
    erw [← Category.assoc,← F.map_comp,y,F.map_comp,Category.assoc]

end
end EPI.Incidence.Coble.NormalPencil

/-! Transport the ordered image while fixing the object and both arrows. -/
namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K]

variable (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩))
include hCover hBasis

/-- A formulation that fixes the actual object and both morphisms. -/
def PencilOn {M : (EPIPaperI.OriginalBinaryHomTwistedSections.J K).Modules} (i : L K (-4) ⟶ M) (p : M ⟶ O K) : Prop :=
  ∃ (z : i ≫ p = 0) (u : (ShortComplex.mk i p z).ShortExact),
    OrderedPencil Q₀ Q₁ h₀ h₁ ⟨M,i,p,z,u⟩

theorem pencil_on_equivalent {M : (EPIPaperI.OriginalBinaryHomTwistedSections.J K).Modules}
    (i : L K (-4) ⟶ M) (p : M ⟶ O K) (N : NormalRow K)
    (h : OrderedPencil Q₀ Q₁ h₀ h₁ N) (j : N.E ≅ M)
    (a : N.i ≫ j.hom = i) (b : j.hom ≫ p = N.p) :
    PencilOn Q₀ Q₁ h₀ h₁ i p := by
  have z : i ≫ p = 0 := by rw [← a,Category.assoc,b,N.w]
  let e : N.sc ≅ ShortComplex.mk i p z := ShortComplex.isoMk (Iso.refl _) j (Iso.refl _)
    (by exact (Category.id_comp i).trans a.symm)
    (by exact b.trans (Category.comp_id N.p).symm)
  have u := ShortComplex.shortExact_of_iso e N.short
  let T : NormalRow K := ⟨M,i,p,z,u⟩
  have eq : unitClass T = unitClass (eulerRow Q₀ Q₁ h₀ h₁ hCover) := by
    apply (ExtRow.same_iff (F:=CategoryTheory.Equivalence.refl)
      (Iso.refl (O K)) T (eulerRow Q₀ Q₁ h₀ h₁ hCover)).mp
    have k : N.Same T := ⟨j,a,b⟩
    exact k.symm.trans h.1
  exact ⟨z,u,normalized_balance Q₀ Q₁ h₀ h₁ hCover T eq,
    normalized_image Q₀ Q₁ h₀ h₁ hCover hBasis T eq⟩

end
end EPI.Incidence.Coble.NormalPencil

/-! Pass from the twisted conormal row to the true dual with both maps as given. -/
namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K]

variable {X : Scheme.{u}} {I : X.IdealSheafData} (h : I.IsEffectiveCartier)
  (e : EPIPaperI.OriginalBinaryHomTwistedSections.J K ≅ I.subscheme)
  (l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal I))

/-- The actual normal sheaf is the dual of the conormal in the moving
surface. Both arrows here are obtained by dualizing and pulling back. -/
def OnActualDual (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (S : conormalRows I) : Prop :=
  PencilOn Q₀ Q₁ h₀ h₁ (pullIn (conormalBundle h) e l S) (pullOut (conormalBundle h) e S)

theorem dual_target :
    ∃ n : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal I),
      ∀ (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (_hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (_hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)) (S : conormalRows I),
        OrderedPencil Q₀ Q₁ h₀ h₁ (normalOfConormal h e l S) →
        OnActualDual h e n Q₀ Q₁ h₀ h₁ S := by
  obtain ⟨n,k⟩ := on_dual (conormalBundle h) e l
  refine ⟨n,?_⟩
  intro Q₀ Q₁ h₀ h₁ hCover hBasis S o
  obtain ⟨j,a,b⟩ := k S
  exact pencil_on_equivalent Q₀ Q₁ h₀ h₁ hCover hBasis _ _ _ o j a b

end
end EPI.Incidence.Coble.NormalPencil

/-! The normal bundle statement on the moving surface with actual maps from the conormal row. -/
namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open EPIPaperI.OriginalBinaryHomTwistedSections (L G)
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjCoordinates (graded ground)
attribute [local instance] overClosed
variable {f : EPIOneMarkedRees.R K}

theorem AtVelocity.mono {Z X : Scheme.{u}} [Z.Over (Spec (.of K))] {M : Z.Modules}
    {j : Z ⟶ X} {B : Realized K M} {t : Motion K → Direction j}
    {S T : B.rows → Prop} (h : AtVelocity B t v f S) (u : ∀ R, S R → T R) :
    AtVelocity B t v f T := by
  obtain ⟨w,n,a,b,c,z,r,g⟩ := h
  exact ⟨w,n,a,b,c,z,r,u _ g⟩

/-- For every ordered pair spanning a base-point-free pencil, the
dual of the actual first order conormal has the Euler maps, and the
image on twisted sections is precisely the given two-dimensional span. -/
theorem dual_pencil [IsAlgClosed K] (d : Function.Injective v)
    (s : Actual v J f) (p : Prime f) (nodes : ∀ i, SplitPolar (v i) f) :
    ∃ C : Realized K (strict v J), (planeEquiv d J C.section₀).val = f ∧
      IsIntegral C.ideal.subscheme ∧
      (∃ e : Proj (graded K 1) ≅ C.ideal.subscheme,
        e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1) ∧
      Nonempty (TangentBase.Family v (TangentBase.Ring K)) ∧
      ∀ {R : Type u} [CommRing R] (F : TangentBase.Family v R),
      ∃ (A : Reduction F.b F.σ v) (P : ∀ w, TangentBase.Slice F A w),
        ∀ (e : Proj (graded K 1) ≅ C.ideal.subscheme)
          (_hg : e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1),
        ∃ l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal),
          ∀ (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
        (_hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
        (_hBasis : LinearIndependent K (fun j : Fin 2 =>
          if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)),
            AtVelocity C (fun w => (P w).model.direction) v f
              (OnActualDual (I:=C.ideal) C.cartier e l Q₀ Q₁ h₀ h₁) := by
  obtain ⟨C,hC,t,m,b,u⟩ := normal_pencil d s p nodes
  refine ⟨C,hC,t,m,b,?_⟩
  intro R _ F
  obtain ⟨A,P,h⟩ := u F
  refine ⟨A,P,?_⟩
  intro e hg
  obtain ⟨l,k⟩ := h e hg
  obtain ⟨n,q⟩ := dual_target (I:=C.ideal) C.cartier e l
  refine ⟨n,?_⟩
  intro Q₀ Q₁ h₀ h₁ cover basis
  exact (k Q₀ Q₁ h₀ h₁ cover basis).mono (q Q₀ Q₁ h₀ h₁ cover basis)

end
end EPI.Incidence.Coble.NormalPencil
