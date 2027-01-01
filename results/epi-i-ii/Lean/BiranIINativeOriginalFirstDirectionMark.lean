import EPI.PlaneBlowupNative
import EPI.PointOrder
import BiranIINativeMarkedFatPointAffineQuotient

/-! The actual first infinitely-near closed mark at a fixed pivot and slope in the original homogeneous Rees localization. -/
namespace BiranII.NativeOriginalFirstDirectionMark
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeMarkedFatPointAffineQuotient
open MvPolynomial
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def directionEval {k : Type u} [Field k]
    (p : k × k) (i : Fin 2) (t : k) : NativeChart p i →+* k :=
  (MvPolynomial.eval (markCoordinate (0,t))).comp
    (EPI.Incidence.Coble.PlaneBlowup.polynomialChart (K := k) p i).symm.toRingHom

def directionMark {k : Type u} [Field k]
    (p : k × k) (i : Fin 2) (t : k) :
    Spec (CommRingCat.of k) ⟶ Proj (actualGrading p) :=
  Spec.map (CommRingCat.ofHom (directionEval p i t)) ≫ chartInclusion p i

theorem actual_original_first_direction_mark
    (k : Type u) [Field k] (p : k × k) (i : Fin 2) (t : k) :
    directionMark p i t ≫ Proj.toSpecCoeff (actualGrading p) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))) ∧
      IsClosedImmersion (directionMark p i t) ∧
      directionEval p i t (radial p i) = 0 ∧
      directionEval p i t (slope p i) = t := by
  let E : EPIOneMarkedRees.R k ≃+* NativeChart p i := EPI.Incidence.Coble.PlaneBlowup.polynomialChart (K := k) p i
  let ρ : NativeChart p i →+* k := directionEval p i t
  let j := chartInclusion p i
  let m := directionMark p i t
  have hEval : ρ.comp (nativeCoeff p i) = MvPolynomial.eval (markCoordinate p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.eval (markCoordinate (0,t))
        ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart (K := k) p i).symm (nativeCoeff p i (MvPolynomial.C c))) =
          MvPolynomial.eval (markCoordinate p) (MvPolynomial.C c)
      simp only [original_map,blow_C,MvPolynomial.eval_C]
    · intro a
      change MvPolynomial.eval (markCoordinate (0,t))
        ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart (K := k) p i).symm (nativeCoeff p i (MvPolynomial.X a))) =
          MvPolynomial.eval (markCoordinate p) (MvPolynomial.X a)
      simp only [original_map,blow_X,map_add,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,
        show markCoordinate ((0 : k),t) (0 : Fin 2) = 0 from rfl,zero_mul,zero_add]
  have hj : j ≫ Proj.toSpecCoeff (actualGrading p) =
      Spec.map (CommRingCat.ofHom (nativeCoeff p i)) :=
    chartInclusion_comp_coeff p i
  have hProj : m ≫ Proj.toSpecCoeff (actualGrading p) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))) := by
    change (Spec.map (CommRingCat.ofHom ρ) ≫ j) ≫ _ = _
    rw [Category.assoc,hj,← Spec.map_comp,← CommRingCat.ofHom_comp,hEval]
  let b := Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* EPIOneMarkedRees.R k))
  have hBase : (MvPolynomial.eval (markCoordinate p)).comp
      (MvPolynomial.C : k →+* EPIOneMarkedRees.R k) = RingHom.id k := by
    apply RingHom.ext
    intro c
    exact MvPolynomial.eval_C c
  have hSection : m ≫ (Proj.toSpecCoeff (actualGrading p) ≫ b) = 𝟙 (Spec (CommRingCat.of k)) := by
    calc
      _ = (m ≫ Proj.toSpecCoeff (actualGrading p)) ≫ b := (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))) ≫ b :=
        congrArg (· ≫ b) hProj
      _ = Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
        dsimp only [b]
        rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hBase]
      _ = _ := Spec.map_id _
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hm : IsClosedImmersion m := isClosedImmersion_of_comp_eq_id _ _ hSection
  have hr : E.symm (radial p i) = MvPolynomial.X (0 : Fin 2) :=
    E.symm_apply_eq.mpr (native_r p i).symm
  have hs : E.symm (slope p i) = MvPolynomial.X (1 : Fin 2) :=
    E.symm_apply_eq.mpr (native_t p i).symm
  have hRad : ρ (radial p i) = 0 := by
    change MvPolynomial.eval (markCoordinate (0,t)) (E.symm (radial p i)) = 0
    calc
      _ = MvPolynomial.eval (markCoordinate (0,t)) (MvPolynomial.X (0 : Fin 2)) :=
        congrArg (MvPolynomial.eval (markCoordinate (0,t))) hr
      _ = markCoordinate (0,t) 0 := MvPolynomial.eval_X _
      _ = _ := rfl
  have hSlope : ρ (slope p i) = t := by
    change MvPolynomial.eval (markCoordinate (0,t)) (E.symm (slope p i)) = t
    calc
      _ = MvPolynomial.eval (markCoordinate (0,t)) (MvPolynomial.X (1 : Fin 2)) :=
        congrArg (MvPolynomial.eval (markCoordinate (0,t))) hs
      _ = markCoordinate (0,t) 1 := MvPolynomial.eval_X _
      _ = _ := rfl
  exact ⟨hProj,hm,hRad,hSlope⟩

end
end BiranII.NativeOriginalFirstDirectionMark
