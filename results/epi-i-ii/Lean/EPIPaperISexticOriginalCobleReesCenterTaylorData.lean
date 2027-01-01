import EPIPaperISexticOriginalCobleOldArmComplement
import EPIPaperISexticOriginalTaylorCoefficientReadback
import EPIPaperISexticOriginalE0MarkedHessianSpecialization

/-! Read the true Taylor data at the exact ten original centers of the old model. The original
Fin 10 order and both marked affine coordinates are unchanged. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleReesCenter (k : Fin 10) : K × K :=
  (originalCobleOldRosterA K k, originalCobleOldRosterB K k)

theorem originalCobleReesCenter_taylor_data (k : Fin 10) :
    let p := originalCobleReesCenter K k
    literalOriginalY0Scalar p.1 p.2 = 0 ∧
      literalOriginalY0LinearU p.1 p.2 = 0 ∧
      literalOriginalY0LinearV p.1 p.2 = 0 := by
  let i := originalCobleFinTenOrder k
  let a := EPI.Roster.embed K (EPI.Roster.model.left i)
  let ha : IsUnit a :=
    EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  let x := literalOriginalE0CenterCoord K a ha 0
  let y := literalOriginalE0CenterCoord K a ha 1
  let r := originalY0MarkedAffineRead K i
  let e := r.comp (Ideal.Quotient.mk (affineImageIdeal K))
  have he : e (literalOriginalY0Equation K) = 0 := by
    change r (Ideal.Quotient.mk (affineImageIdeal K) (literalOriginalY0Equation K)) = 0
    rw [literalOriginalY0Equation_class_zero, map_zero]
  have ex : e (MvPolynomial.X (0 : Fin 2)) = x := rfl
  have ey : e (MvPolynomial.X (1 : Fin 2)) = y := rfl
  have eqn := literalOriginalY0Equation_map K e
  change e (literalOriginalY0Equation K) =
    literalOriginalY0Scalar (e (MvPolynomial.X (0 : Fin 2))) (e (MvPolynomial.X (1 : Fin 2))) at eqn
  rw [ex, ey] at eqn
  have h0 : literalOriginalY0Scalar x y = 0 := eqn.symm.trans he
  have hg : literalOriginalY0Gradient K x y 0 = 0 ∧
      literalOriginalY0Gradient K x y 1 = 0 :=
    literalOriginalY0Gradient_zero_atRoster K EPI.Roster.model (EPI.Roster.embed K)
      (EPI.Roster.embed_injective K) i
  exact ⟨h0, (literalOriginalY0LinearU_read K x y).symm.trans hg.1,
    (literalOriginalY0LinearV_read K x y).symm.trans hg.2⟩

theorem originalCobleReesCenter_quadratic_nonzero (k : Fin 10) :
    let p := originalCobleReesCenter K k
    ¬ (literalOriginalY0QuadUU p.1 p.2 = 0 ∧
      literalOriginalY0QuadUV p.1 p.2 = 0 ∧ literalOriginalY0QuadVV p.1 p.2 = 0) := by
  let p := originalCobleReesCenter K k
  let i := originalCobleFinTenOrder k
  have h : literalSexticActualHessianDiscriminant K p.1 p.2 ≠ 0 :=
    originalY0MarkedHessianDiscriminant_ne_zero K i
  change ¬ (literalOriginalY0QuadUU p.1 p.2 = 0 ∧
    literalOriginalY0QuadUV p.1 p.2 = 0 ∧ literalOriginalY0QuadVV p.1 p.2 = 0)
  rintro ⟨h₀,h₁,h₂⟩
  apply h
  calc
    _ = (literalOriginalY0QuadUV p.1 p.2)^2 -
        4 * literalOriginalY0QuadUU p.1 p.2 * literalOriginalY0QuadVV p.1 p.2 :=
      (literalOriginalY0Quad_discriminant_eq_actualHessian K p.1 p.2).symm
    _ = 0 := by simp [h₀, h₁, h₂]

end EPIPaperISexticProj.E0AlgebraicSpecialization
