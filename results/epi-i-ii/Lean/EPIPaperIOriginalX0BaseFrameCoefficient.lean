import EPIPaperIActualPlaneChartZeroTwistFrameCore

/-! The genuine X₀ coefficient, on every actual subopen of D₊X₀. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0BaseFrameCoefficient

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev twist (n : ℤ) := Proj.twistingSheaf (grade K) n

/-- Change only the twist index when n=0, then apply the actual structure
ring comparison. -/
private def zeroCoordinate (n : ℤ) (hn : n = 0) (V : (originalPlane K).Opens) :
    Γ(twist K n, V) ≃ₗ[Γ(originalPlane K, V)] Γ(originalPlane K, V) := by
  subst n
  exact (Proj.sectionsLinearEquivTwistingSheafZero (grade K) V).symm

private theorem zeroCoordinate_val (n : ℤ) (hn : n = 0) (V : (originalPlane K).Opens)
    (s : Γ(twist K n, V)) (x : V) :
    ((zeroCoordinate K n hn V s).val x).val = s.val x := by
  subst n
  exact Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val (𝒜 := grade K) V s x

private theorem zeroCoordinate_restrict (n : ℤ) (hn : n = 0)
    {V W : (originalPlane K).Opens} (j : V ⟶ W) (s : Γ(twist K n, W)) :
    zeroCoordinate K n hn V ((twist K n).presheaf.map j.op s) =
      ((originalPlane K).presheaf.map j.op).hom (zeroCoordinate K n hn W s) := by
  subst n
  let EV := Proj.sectionsLinearEquivTwistingSheafZero (grade K) V
  let EW := Proj.sectionsLinearEquivTwistingSheafZero (grade K) W
  change EV.symm ((twist K 0).presheaf.map j.op s) =
    ((originalPlane K).presheaf.map j.op).hom (EW.symm s)
  apply EV.injective
  calc
    _ = (twist K 0).presheaf.map j.op s := EV.apply_symm_apply _
    _ = (twist K 0).presheaf.map j.op (EW (EW.symm s)) :=
      congrArg (fun t : Γ(twist K 0, W) => (twist K 0).presheaf.map j.op t)
        (EW.apply_symm_apply s).symm
    _ = _ := (Proj.sectionsLinearEquivTwistingSheafZero_res j (EW.symm s)).symm

/-- The restriction of the same native inverse frame, not a separate
choice of trivialization on V. -/
def inverseOn (D : ℕ) {V : (originalPlane K).Opens} (hV : V ≤ originalOpen K) :
    Γ(twist K (-(D : ℤ)), V) :=
  (twist K (-(D : ℤ))).presheaf.map (homOfLE hV).op (x₀InverseFrame K D)

private theorem inverseOn_restrict (D : ℕ)
    {V W : (originalPlane K).Opens} (j : V ⟶ W)
    (hV : V ≤ originalOpen K) (hW : W ≤ originalOpen K) :
    (twist K (-(D : ℤ))).presheaf.map j.op (inverseOn K D hW) = inverseOn K D hV := by
  let L := twist K (-(D : ℤ))
  let u := x₀InverseFrame K D
  let h : W ⟶ originalOpen K := homOfLE hW
  let g : V ⟶ originalOpen K := homOfLE hV
  have hh : h.op ≫ j.op = g.op := Subsingleton.elim _ _
  change L.presheaf.map j.op (L.presheaf.map h.op u) = L.presheaf.map g.op u
  exact (ConcreteCategory.comp_apply (L.presheaf.map h.op) (L.presheaf.map j.op) u).symm.trans
    (congrArg (fun f : Γ(L, originalOpen K) ⟶ Γ(L, V) => f u)
      ((L.presheaf.map_comp h.op j.op).symm.trans (congrArg L.presheaf.map hh)))

/-- This really is a linear map over Γ(X,V): multiply by the actual
1/X₀ᴰ restricted to V, then identify the degree-zero twist with O_X. -/
def coefficientLin (D : ℕ) {V : (originalPlane K).Opens} (hV : V ≤ originalOpen K) :
    Γ(twist K (D : ℤ), V) →ₗ[Γ(originalPlane K, V)] Γ(originalPlane K, V) :=
  (zeroCoordinate K (-(D : ℤ) + (D : ℤ)) (neg_add_cancel (D : ℤ)) V).toLinearMap.comp
    (Proj.twistingSheaf.mul (grade K) V (-(D : ℤ)) (D : ℤ) (inverseOn K D hV))

/-- Restriction naturality on the original projective-plane opens. -/
theorem coefficientLin_restrict (D : ℕ)
    {V W : (originalPlane K).Opens} (j : V ⟶ W)
    (hV : V ≤ originalOpen K) (hW : W ≤ originalOpen K) (s : Γ(twist K (D : ℤ), W)) :
    coefficientLin K D hV ((twist K (D : ℤ)).presheaf.map j.op s) =
      ((originalPlane K).presheaf.map j.op).hom (coefficientLin K D hW s) := by
  let n : ℤ := -(D : ℤ) + (D : ℤ)
  let hn : n = 0 := neg_add_cancel (D : ℤ)
  let h := Proj.twistingSheaf.mul (grade K) W (-(D : ℤ)) (D : ℤ) (inverseOn K D hW) s
  have hh : (twist K n).presheaf.map j.op h =
      Proj.twistingSheaf.mul (grade K) V (-(D : ℤ)) (D : ℤ) (inverseOn K D hV)
        ((twist K (D : ℤ)).presheaf.map j.op s) := by
    exact (Proj.twistingSheaf.res_mul j (inverseOn K D hW) s).trans
      (congrArg (fun u : Γ(twist K (-(D : ℤ)), V) =>
        Proj.twistingSheaf.mul (grade K) V (-(D : ℤ)) (D : ℤ) u
          ((twist K (D : ℤ)).presheaf.map j.op s)) (inverseOn_restrict K D j hV hW))
  exact (congrArg (fun u : Γ(twist K n, V) => zeroCoordinate K n hn V u) hh.symm).trans
    (zeroCoordinate_restrict K n hn j h)

/-- Evaluate at the restriction of the same native X₀ᴰ frame. -/
theorem coefficientLin_frame (D : ℕ) {V : (originalPlane K).Opens} (hV : V ≤ originalOpen K) :
    coefficientLin K D hV
      ((twist K (D : ℤ)).presheaf.map (homOfLE hV).op (x₀Frame K D)) = 1 := by
  let j : V ⟶ originalOpen K := homOfLE hV
  let s := (twist K (D : ℤ)).presheaf.map j.op (x₀Frame K D)
  let n : ℤ := -(D : ℤ) + (D : ℤ)
  let hn : n = 0 := neg_add_cancel (D : ℤ)
  let u := Proj.twistingSheaf.mul (grade K) V (-(D : ℤ)) (D : ℤ) (inverseOn K D hV) s
  refine Subtype.ext (funext (fun (x : V) => HomogeneousLocalization.val_injective _ ?_))
  have hu : u.val x = 1 :=
    (Proj.twistingSheaf.mul_apply (inverseOn K D hV) s x).trans
      ((congrArg₂ (fun a b : localAt K (j x) => a * b)
        (Proj.twistingSheaf.res_apply j (x₀InverseFrame K D) x)
        (Proj.twistingSheaf.res_apply j (x₀Frame K D) x)).trans
      ((Proj.twistingSheaf.mul_apply (x₀InverseFrame K D) (x₀Frame K D) (j x)).symm.trans
        (x₀Frame_pairing K D (j x))))
  have hOne : (((1 : Γ(originalPlane K, V)).val x).val : localAt K (j x)) = 1 := by
    change (1 : HomogeneousLocalization (grade K)
      (Ideal.primeCompl x.val.asHomogeneousIdeal.toIdeal (hp := x.val.isPrime))).val = 1
    exact HomogeneousLocalization.val_one
  exact (zeroCoordinate_val K n hn V u x).trans (hu.trans hOne.symm)

end
end EPIPaperI.OriginalX0BaseFrameCoefficient
