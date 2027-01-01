import EPIPaperIOriginalX0BaseFrameModule

/-! The coefficient of the original X₀ᴰ frame is an actual isomorphism on the original open
subscheme. -/

open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0BaseFrameIso

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0BaseFrameCoefficient EPIPaperI.OriginalX0BaseFrameModule

universe u
noncomputable section
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The same coefficient is bijective on every genuine subopen. -/
theorem coefficientLin_bijective (D : ℕ) {V : (originalPlane K).Opens}
    (hV : V ≤ originalOpen K) : Function.Bijective (coefficientLin K D hV) := by
  let L := Proj.twistingSheaf (grade K) (D : ℤ)
  let j : V ⟶ originalOpen K := homOfLE hV
  let F := L.presheaf.map j.op (x₀Frame K D)
  let G := coefficientLin K D hV
  constructor
  · intro s t h
    have hMul :
        Proj.twistingSheaf.mul (grade K) V (-(D : ℤ)) (D : ℤ) (inverseOn K D hV) s =
        Proj.twistingSheaf.mul (grade K) V (-(D : ℤ)) (D : ℤ) (inverseOn K D hV) t := by
      change coefficientLin K D hV s = coefficientLin K D hV t at h
      unfold coefficientLin at h
      exact LinearEquiv.injective _ h
    apply Proj.twistingSheaf.ext
    intro x
    let A := inverseOn K D hV
    have hAt : A.val x * s.val x = A.val x * t.val x :=
      (Proj.twistingSheaf.mul_apply A s x).symm.trans
        ((congrArg (fun z => z.val x) hMul).trans (Proj.twistingSheaf.mul_apply A t x))
    have hPair : A.val x * F.val x = 1 :=
      ((congrArg₂ (fun a b : localAt K (j x) => a * b)
        (Proj.twistingSheaf.res_apply j (x₀InverseFrame K D) x)
        (Proj.twistingSheaf.res_apply j (x₀Frame K D) x))).trans
      ((Proj.twistingSheaf.mul_apply (x₀InverseFrame K D) (x₀Frame K D) (j x)).symm.trans
        (x₀Frame_pairing K D (j x)))
    calc
      s.val x = (A.val x * F.val x) * s.val x := by rw [hPair, one_mul]
      _ = F.val x * (A.val x * s.val x) :=
        (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
      _ = F.val x * (A.val x * t.val x) := congrArg (fun z => F.val x * z) hAt
      _ = (A.val x * F.val x) * t.val x :=
        (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      _ = t.val x := by rw [hPair, one_mul]
  · intro a
    have hF : G F = 1 := coefficientLin_frame K D hV
    refine ⟨a • F, ?_⟩
    exact (G.map_smul a F).trans
      ((congrArg (fun z : Γ(originalPlane K, V) => a • z) hF).trans (mul_one a))

/-- The genuine all-subopen morphism, not just a map on top sections, is an iso. -/
theorem chartCoefficient_isIso (D : ℕ) : IsIso (chartCoefficient K D) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let A := (Proj.twistingSheaf (grade K) (D : ℤ)).restrictAppIso (originalOpen K).ι V
  let B := (originalOpen K).ι.appIso V
  let c := coefficientLin K D ((originalOpen K).ι_image_le V)
  have hA : Function.Bijective A.hom := ConcreteCategory.bijective_of_isIso A.hom
  have hB : Function.Bijective B.hom.hom := B.commRingCatIsoToRingEquiv.bijective
  have hc : Function.Bijective c := coefficientLin_bijective K D ((originalOpen K).ι_image_le V)
  let F : Γ(chartTwist K D, V) → Γ((originalOpen K).toScheme, V) :=
    fun s => (chartCoefficient K D).app V s
  change Function.Bijective F
  have he : F = (fun s => B.hom.hom (c (A.hom s))) :=
    funext (chartCoefficient_app K D V)
  rw [he]
  exact hB.comp (hc.comp hA)

def chartFrameIso (D : ℕ) : chartTwist K D ≅ chartUnit K :=
  let _ : IsIso (chartCoefficient K D) := chartCoefficient_isIso K D
  asIso (chartCoefficient K D)

/-- The inverse of this very coefficient sends one to the same original frame. -/
theorem chartFrameIso_inv_top (D : ℕ) :
    (chartFrameIso K D).inv.app (⊤ : (originalOpen K).toScheme.Opens)
      (1 : Γ((originalOpen K).toScheme, ⊤)) = chartFrameTop K D := by
  let U := originalOpen K
  let E := chartFrameIso K D
  let t := chartFrameTop K D
  let T : U.toScheme.Opens := ⊤
  have h : E.inv.app T (E.hom.app T t) = t :=
    congrArg (fun g : chartTwist K D ⟶ chartTwist K D => g.app T t) E.hom_inv_id
  have hOne : E.hom.app T t = (1 : Γ(U.toScheme, T)) := chartCoefficient_top_frame K D
  exact (congrArg (fun a : Γ(U.toScheme, T) => E.inv.app T a) hOne.symm).trans h

end
end EPIPaperI.OriginalX0BaseFrameIso
