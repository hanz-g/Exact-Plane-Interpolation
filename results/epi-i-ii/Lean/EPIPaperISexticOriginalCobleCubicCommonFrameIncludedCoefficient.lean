import EPIPaperISexticOriginalCobleOriginalCubicSquareOnOldGammaExceptionalUnion

/-! Read the SAME F/C² ambient iso on any actual chart of its
neighbourhood. Taking sections through open restriction keeps both
original O(6) arrows and the exact ambient ideal insertion. -/
noncomputable section
namespace EPI.ActualNativeRestrictedCommonFrame
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeRestrictedCommonFrameSection
    {X : Scheme.{u}} {D : X.Modules} (U : X.Opens)
    (e : (O X).restrict U.ι ≅ D.restrict U.ι) (W : U.toScheme.Opens) :
    Γ(D,U.ι ''ᵁ W) :=
  (D.restrictAppIso U.ι W).hom
    (e.hom.app W ((restrictUnitIso U.ι).inv.app W (1 : Γ(U.toScheme,W))))

theorem actual_native_restricted_common_frame_section_eq
    {X : Scheme.{u}} {D M : X.Modules} (U : X.Opens)
    (e : (O X).restrict U.ι ≅ D.restrict U.ι)
    (F : O X ⟶ M) (G : D ⟶ M)
    (he : e.hom ≫ (restrictFunctor U.ι).map G = (restrictFunctor U.ι).map F)
    (W : U.toScheme.Opens) :
    G.app (U.ι ''ᵁ W) (actualNativeRestrictedCommonFrameSection U e W) =
      F.app (U.ι ''ᵁ W) (1 : Γ(X,U.ι ''ᵁ W)) := by
  let V := U.ι ''ᵁ W
  let r := (restrictUnitIso U.ι).inv.app W (1 : Γ(U.toScheme,W))
  let a := (O X).restrictAppIso U.ι W
  have hr : a.hom r = (1 : Γ(X,V)) := by
    apply (ConcreteCategory.bijective_of_isIso (U.ι.appIso W).hom).injective
    have h : (restrictUnitIso U.ι).hom.app W r = (1 : Γ(U.toScheme,W)) :=
      congrArg (fun z : O U.toScheme ⟶ O U.toScheme => z.app W (1 : Γ(U.toScheme,W)))
        (restrictUnitIso U.ι).inv_hom_id
    have hUnit : (restrictUnitIso U.ι).hom.app W r = (U.ι.appIso W).hom (a.hom r) := rfl
    exact hUnit.symm.trans (h.trans (map_one (U.ι.appIso W).hom.hom).symm)
  have hNatG : ((restrictFunctor U.ι).map G).app W ≫ (M.restrictAppIso U.ι W).hom =
      (D.restrictAppIso U.ι W).hom ≫ G.app (U.ι ''ᵁ W) := rfl
  have hNatF : ((restrictFunctor U.ι).map F).app W ≫ (M.restrictAppIso U.ι W).hom =
      ((O X).restrictAppIso U.ι W).hom ≫ F.app (U.ι ''ᵁ W) := rfl
  have hg := ConcreteCategory.congr_hom hNatG (e.hom.app W r)
  have hf := ConcreteCategory.congr_hom hNatF r
  have h := congrArg (fun z : (O X).restrict U.ι ⟶ M.restrict U.ι => z.app W r) he
  change G.app V ((D.restrictAppIso U.ι W).hom (e.hom.app W r)) = F.app V (1 : Γ(X,V))
  exact hg.symm.trans ((congrArg (M.restrictAppIso U.ι W).hom h).trans
    (hf.trans (congrArg (F.app V).hom hr)))

end EPI.ActualNativeRestrictedCommonFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRestrictedCommonFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i

theorem original_coble_actual_cubic_common_frame_included_coefficient
    (i : Fin 10) (p : planeGrade K 3) (U : (Y K).Opens)
    (e : (O (Y K)).restrict U.ι ≅ (D K i).sheaf.restrict U.ι)
    (he : e.hom ≫ (restrictFunctor U.ι).map ((D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K p) =
      (restrictFunctor U.ι).map (originalCobleOldSexticPulledArrow K))
    (W : U.toScheme.Opens) (j : Fin 3)
    (hV : U.ι ''ᵁ W ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K j) :
    let V := U.ι ''ᵁ W
    let s := actualNativeRestrictedCommonFrameSection U e W
    let C : Γ(Y K,V) := originalCobleOldPulledCubicCoefficient K p j V hV
    let F : Γ(Y K,V) := originalCobleOldPulledSexticCoefficient K j V hV
    let t : Γ(Y K,V) := Scheme.Modules.Hom.app (X := Y K) (D K i).sheafι V s
    C^2 * t = F := by
  let V := U.ι ''ᵁ W
  let s := actualNativeRestrictedCommonFrameSection U e W
  have hs := actual_native_restricted_common_frame_section_eq U e
    (originalCobleOldSexticPulledArrow K) ((D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K p) he W
  obtain ⟨hBasis,hF,hC⟩ := original_coble_old_cubic_square_and_sextic_native_same_frame K p j V hV
  let t : Γ(Y K,V) := (D K i).sheafι.app V s
  let f : Γ(originalCobleOldHomogeneousPulledTwist K 6,V) := originalCobleOldHomogeneousPulledChartFrameSection K 6 j V hV
  let r : Γ(Y K,V) := originalCobleOldPulledCubicCoefficient K p j V hV
  let z : Γ(Y K,V) := originalCobleOldPulledSexticCoefficient K j V hV
  let CArrow : O (Y K) ⟶ originalCobleOldHomogeneousPulledTwist K 6 := originalCobleOldCubicSquarePulledArrow K p
  let FArrow : O (Y K) ⟶ originalCobleOldHomogeneousPulledTwist K 6 := originalCobleOldSexticPulledArrow K
  have h : CArrow.app V t = FArrow.app V (1 : Γ(Y K,V)) := hs
  have h' : CArrow.app V t = (t*r^2) • f := by
    have ht : t = t • (1 : Γ(Y K,V)) := (mul_one t).symm
    calc
      _ = CArrow.app V (t • (1 : Γ(Y K,V))) :=
        congrArg (CArrow.app V).hom ht
      _ = t • CArrow.app V (1 : Γ(Y K,V)) :=
        CArrow.app_smul t _
      _ = t • (r^2 • f) := congrArg (fun a => t • a) hC
      _ = (t*r^2) • f := smul_smul t (r^2) f
  change r^2 * t = z
  exact (mul_comm _ _).trans (hBasis.injective (h'.symm.trans (h.trans hF)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
