import EPIPaperISexticOriginalCobleOldMarkFibreNativeLaurent
import EPICobleNativePolynomialLaurentConstants

/-! Actual regular functions on the original left marked exceptional
fibre have the same constant coefficient on its two chosen true
polynomial charts. This uses the actual scheme overlap readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPI.CobleNativePolynomialLaurentConstants EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

abbrev originalOldFibreSpecCoefficient {X : Scheme.{u}} {R : CommRingCat.{u}}
    (a : Spec R ⟶ X) : Γ(X,⊤) ⟶ R := a.appTop ≫ (Scheme.ΓSpecIso R).hom

theorem originalOldFibreSpecCoefficient_func {X : Scheme.{u}} {R S : CommRingCat.{u}}
    (a : Spec R ⟶ X) (f : R ⟶ S) :
    originalOldFibreSpecCoefficient (Spec.map f ≫ a) =
      originalOldFibreSpecCoefficient a ≫ f := by
  unfold originalOldFibreSpecCoefficient
  rw [Scheme.Hom.comp_appTop,Category.assoc,Scheme.ΓSpecIso_naturality,←Category.assoc]

attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_old_Ei_global_functions_are_same_constant_on_true_charts
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (s : Γ(OldMarkedFibre₁ K i,⊤)) :
    ∃ c : K, ∀ j : Fin 2, (originalOldFibreSpecCoefficient (C.arrow j)).hom s = Polynomial.C c := by
  let P := CommRingCat.of (Polynomial K)
  let T := CommRingCat.of (standardBinaryLaurentRing K)
  let f : P ⟶ T := CommRingCat.ofHom (algebraMap (Polynomial K) (standardBinaryLaurentRing K))
  let g : P ⟶ T := CommRingCat.ofHom (standardBinaryLaurentReverse K)
  let p := (originalOldFibreSpecCoefficient (C.arrow 0)).hom s
  let q := (originalOldFibreSpecCoefficient (C.arrow 1)).hom s
  obtain ⟨e,hL,hR⟩ := original_old_marked_fibre_both_native_Laurent_arrows K C
  have hE : Spec.map f ≫ C.arrow 0 = Spec.map g ≫ C.arrow 1 := by
    calc
      _ = (e.hom ≫ pullback.fst (C.arrow 0) (C.arrow 1)) ≫ C.arrow 0 :=
        congrArg (fun a => a ≫ C.arrow 0) hL.symm
      _ = e.hom ≫ (pullback.fst (C.arrow 0) (C.arrow 1) ≫ C.arrow 0) := Category.assoc _ _ _
      _ = e.hom ≫ (pullback.snd (C.arrow 0) (C.arrow 1) ≫ C.arrow 1) :=
        congrArg (fun a => e.hom ≫ a) pullback.condition
      _ = (e.hom ≫ pullback.snd (C.arrow 0) (C.arrow 1)) ≫ C.arrow 1 := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun a => a ≫ C.arrow 1) hR
  have h : f.hom p = g.hom q :=
    congrArg (fun a : Γ(OldMarkedFibre₁ K i,⊤) ⟶ T => a.hom s)
      ((originalOldFibreSpecCoefficient_func (C.arrow 0) f).symm.trans
        ((congrArg (fun a => originalOldFibreSpecCoefficient a) hE).trans
          (originalOldFibreSpecCoefficient_func (C.arrow 1) g)))
  obtain ⟨c,hp,hq⟩ := native_binary_compatible_polynomials_are_same_constant K p q h
  refine ⟨c,?_⟩
  intro j
  fin_cases j
  · exact hp
  · exact hq

end EPIPaperISexticProj.E0AlgebraicSpecialization
