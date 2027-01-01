import EPIPaperICobleStandardBinaryFiniteEulerPolynomialArrow

/-! Thin polynomial evaluation of the literal finite Euler shear.
The theorem is ring-generic so the actual Coble Rees endpoint does
not unfold the large original coefficient carrier during this proof. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open scoped Polynomial
universe u
variable (K D R : Type u) [Field K] [CommRing D] [CommRing R] [Algebra K D]
private abbrev y : (K[X])[X] := Polynomial.C Polynomial.X
private abbrev z : (K[X])[X] := Polynomial.X

private theorem finite_eval_C (δ : D) (c : K) :
    standardBinaryFiniteEulerPolynomialMap K D δ (Polynomial.C c) =
      Polynomial.C (algebraMap K D c) := by
  let f : K →+* D[X] := (Polynomial.C : D→+*D[X]).comp (algebraMap K D)
  change Polynomial.eval₂ f (Polynomial.X+Polynomial.C δ) (Polynomial.C c)=_
  exact Polynomial.eval₂_C f _

private theorem finite_eval_X (δ : D) :
    standardBinaryFiniteEulerPolynomialMap K D δ Polynomial.X =
      Polynomial.X+Polynomial.C δ := by
  let f : K →+* D[X] := (Polynomial.C : D→+*D[X]).comp (algebraMap K D)
  change Polynomial.eval₂ f (Polynomial.X+Polynomial.C δ) Polynomial.X=_
  exact Polynomial.eval₂_X f _

private theorem finite_shear_C
    (f : D →+* R) (p : (K[X])[X] →+* R) (δ : D)
    (hC : ∀ c : K, f (algebraMap K D c)=p (Polynomial.C (Polynomial.C c)))
    (c : K) :
    (Polynomial.eval₂RingHom f (p (z K-(y K)^2)))
      (standardBinaryFiniteEulerPolynomialMap K D δ (Polynomial.C c)) =
        p ((Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) (Polynomial.C c)) := by
  let g : D[X] →+* R := Polynomial.eval₂RingHom f (p (z K-(y K)^2))
  let H : K[X] →+* D[X] := standardBinaryFiniteEulerPolynomialMap K D δ
  let b : K[X] →+* (K[X])[X] := Polynomial.mapRingHom (Polynomial.C : K→+*K[X])
  have h₁ : H (Polynomial.C c)=Polynomial.C (algebraMap K D c) := finite_eval_C K D δ c
  have h₂ : g (Polynomial.C (algebraMap K D c))=f (algebraMap K D c) :=
    Polynomial.eval₂_C f (p (z K-(y K)^2))
  have h₃ : b (Polynomial.C c)=Polynomial.C (Polynomial.C c) :=
    Polynomial.map_C (Polynomial.C : K→+*K[X])
  exact (congrArg (fun a : D[X] => g a) h₁).trans
    (h₂.trans ((hC c).trans (congrArg (fun a : (K[X])[X] => p a) h₃).symm))

private theorem finite_shear_X
    (f : D →+* R) (p : (K[X])[X] →+* R) (δ : D)
    (hδ : f δ=p ((y K)^2)) :
    (Polynomial.eval₂RingHom f (p (z K-(y K)^2)))
      (standardBinaryFiniteEulerPolynomialMap K D δ Polynomial.X) =
        p ((Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) Polynomial.X) := by
  let g : D[X] →+* R := Polynomial.eval₂RingHom f (p (z K-(y K)^2))
  let H : K[X] →+* D[X] := standardBinaryFiniteEulerPolynomialMap K D δ
  let b : K[X] →+* (K[X])[X] := Polynomial.mapRingHom (Polynomial.C : K→+*K[X])
  have h₁ : H Polynomial.X=Polynomial.X+Polynomial.C δ := finite_eval_X K D δ
  have h₂ : g (Polynomial.X+Polynomial.C δ)=g Polynomial.X+g (Polynomial.C δ) := map_add g _ _
  have h₃ : g Polynomial.X=p (z K-(y K)^2) := Polynomial.eval₂_X f _
  have h₄ : g (Polynomial.C δ)=p ((y K)^2) := (Polynomial.eval₂_C f (p (z K-(y K)^2))).trans hδ
  have h₅ : p (z K-(y K)^2)+p ((y K)^2)=p (z K) :=
    (map_add p (z K-(y K)^2) ((y K)^2)).symm.trans
      (congrArg (fun a : (K[X])[X] => p a) (sub_add_cancel (z K) ((y K)^2)))
  have h₆ : b Polynomial.X=z K := Polynomial.map_X (Polynomial.C : K→+*K[X])
  exact (congrArg (fun a : D[X] => g a) h₁).trans
    (h₂.trans ((congrArg₂ (fun x y : R => x+y) h₃ h₄).trans
      (h₅.trans (congrArg (fun a : (K[X])[X] => p a) h₆).symm)))

theorem standardBinaryFiniteEulerPolynomialMap_eval_shear
    (f : D →+* R) (p : (K[X])[X] →+* R) (δ : D)
    (hC : ∀ c : K, f (algebraMap K D c)=p (Polynomial.C (Polynomial.C c)))
    (hδ : f δ=p ((y K)^2)) :
    (Polynomial.eval₂RingHom f (p (z K-(y K)^2))).comp
      (standardBinaryFiniteEulerPolynomialMap K D δ) =
      p.comp (Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) :=
  Polynomial.ringHom_ext (finite_shear_C K D R f p δ hC)
    (finite_shear_X K D R f p δ hδ)

end EPIPaperI.CobleSecondBlowupChart
