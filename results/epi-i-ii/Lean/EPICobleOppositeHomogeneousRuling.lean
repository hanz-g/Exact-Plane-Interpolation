import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The homogeneous ruling substitution used in Paper I (13.5).
The exact adjugate substitution composes to scalar dilation; on degree h
this is determinant to power h, not determinant to power one. -/
noncomputable section
namespace EPI.CobleOppositeRuling

set_option autoImplicit false
open MvPolynomial
universe u

abbrev BinaryForm (L : Type u) [Field L] (h : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) L h

variable {L : Type u} [Field L]

def rulingRows (a b c d : L) : Fin 2 → MvPolynomial (Fin 2) L :=
  Fin.cases (C a * X 0 + C b * X 1) (fun _ => C c * X 0 + C d * X 1)

def rulingChange (a b c d : L) : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
  MvPolynomial.aeval (rulingRows a b c d)

private theorem rulingChange_X_zero (a b c d : L) :
    rulingChange a b c d (X 0) = C a * X 0 + C b * X 1 :=
  MvPolynomial.aeval_X _ _

private theorem rulingChange_X_one (a b c d : L) :
    rulingChange a b c d (X 1) = C c * X 0 + C d * X 1 :=
  MvPolynomial.aeval_X _ _

private theorem ruling_apply_linear (f : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L)
    (x y : L) :
    f (C x * X 0 + C y * X 1) = C x * f (X 0) + C y * f (X 1) := by
  have h (a : L) : f (C a) = C a := f.commutes a
  rw [map_add,map_mul,map_mul,h,h]

private theorem rulingChange_comp (a b c d e f g k : L) :
    (rulingChange a b c d).comp (rulingChange e f g k) =
      rulingChange (e*a+f*c) (e*b+f*d) (g*a+k*c) (g*b+k*d) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change rulingChange a b c d (rulingChange e f g k (X (0 : Fin 2))) =
      rulingChange (e*a+f*c) (e*b+f*d) (g*a+k*c) (g*b+k*d) (X (0 : Fin 2))
    rw [rulingChange_X_zero e f g k,ruling_apply_linear,rulingChange_X_zero a b c d,
      rulingChange_X_one a b c d,rulingChange_X_zero]
    simp only [map_add,map_mul]
    ring
  · change rulingChange a b c d (rulingChange e f g k (X (1 : Fin 2))) =
      rulingChange (e*a+f*c) (e*b+f*d) (g*a+k*c) (g*b+k*d) (X (1 : Fin 2))
    rw [rulingChange_X_one e f g k,ruling_apply_linear,rulingChange_X_zero a b c d,
      rulingChange_X_one a b c d,rulingChange_X_one]
    simp only [map_add,map_mul]
    ring

def oppositeDet (z a b : L) : L := a^2 - z*b^2

private theorem oppositeAdj_comp (z a b : L) :
    (rulingChange a (-b) (-(z*b)) a).comp (rulingChange a b (z*b) a) =
      rulingChange (oppositeDet z a b) 0 0 (oppositeDet z a b) := by
  rw [rulingChange_comp]
  unfold oppositeDet
  congr 1 <;> ring

private theorem opposite_comp_adj (z a b : L) :
    (rulingChange a b (z*b) a).comp (rulingChange a (-b) (-(z*b)) a) =
      rulingChange (oppositeDet z a b) 0 0 (oppositeDet z a b) := by
  rw [rulingChange_comp]
  unfold oppositeDet
  congr 1 <;> ring

def homogeneousRulingChange (h : ℕ) (a b c d : L) : BinaryForm L h →ₗ[L] BinaryForm L h where
  toFun p := ⟨rulingChange a b c d p.val, by
    have hh : ∀ i : Fin 2, (rulingRows a b c d i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X d 1)
    have hp : p.val.IsHomogeneous h := p.property
    change (MvPolynomial.aeval (rulingRows a b c d) p.val).IsHomogeneous h
    simpa only [one_mul] using hp.aeval _ hh⟩
  map_add' p q := Subtype.ext ((rulingChange a b c d).map_add p.val q.val)
  map_smul' s p := Subtype.ext ((rulingChange a b c d).toLinearMap.map_smul s p.val)

private theorem homogeneousRulingChange_diagonal (h : ℕ) (r : L) (p : BinaryForm L h) :
    homogeneousRulingChange h r 0 0 r p = r^h • p := by
  apply Subtype.ext
  change MvPolynomial.aeval (rulingRows r 0 0 r) p.val = r^h • p.val
  have hr : rulingRows r 0 0 r = r • (X : Fin 2 → MvPolynomial (Fin 2) L) := by
    funext i
    fin_cases i
    · change C r * X 0 + C (0 : L) * X 1 = r • (X 0 : MvPolynomial (Fin 2) L)
      rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_zero,zero_mul,add_zero]
    · change C (0 : L) * X 0 + C r * X 1 = r • (X 1 : MvPolynomial (Fin 2) L)
      rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_zero,zero_mul,zero_add]
  have hp : p.val.IsHomogeneous h := p.property
  rw [hr,hp.aeval_smul,MvPolynomial.aeval_X_left_apply]

theorem homogeneous_opposite_adjugate_apply (h : ℕ) (z a b : L) (p : BinaryForm L h) :
    homogeneousRulingChange h a (-b) (-(z*b)) a (homogeneousRulingChange h a b (z*b) a p) =
      (oppositeDet z a b)^h • p := by
  have e := congrArg (fun f : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L => f p.val)
    (oppositeAdj_comp z a b)
  exact (Subtype.ext e).trans (homogeneousRulingChange_diagonal h _ p)

theorem homogeneous_opposite_apply_adjugate (h : ℕ) (z a b : L) (p : BinaryForm L h) :
    homogeneousRulingChange h a b (z*b) a (homogeneousRulingChange h a (-b) (-(z*b)) a p) =
      (oppositeDet z a b)^h • p := by
  have e := congrArg (fun f : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L => f p.val)
    (opposite_comp_adj z a b)
  exact (Subtype.ext e).trans (homogeneousRulingChange_diagonal h _ p)

def homogeneousOppositeTransform (h : ℕ) (z a b s : L)
    (hD : oppositeDet z a b ≠ 0) (hs : s ≠ 0) :
    BinaryForm L h ≃ₗ[L] BinaryForm L h := by
  let D := oppositeDet z a b
  let s' := (s*D^h)⁻¹
  have hU : s*D^h ≠ 0 := mul_ne_zero hs (pow_ne_zero h hD)
  refine
    { toFun := fun p => s • homogeneousRulingChange h a b (z*b) a p
      invFun := fun p => s' • homogeneousRulingChange h a (-b) (-(z*b)) a p
      map_add' := fun p q => by rw [map_add,smul_add]
      map_smul' := fun r p => by
        change s • homogeneousRulingChange h a b (z*b) a (r • p) =
          r • s • homogeneousRulingChange h a b (z*b) a p
        rw [map_smul]
        exact smul_comm s r _
      left_inv := fun p => ?_
      right_inv := fun p => ?_ }
  · change s' • homogeneousRulingChange h a (-b) (-(z*b)) a
      (s • homogeneousRulingChange h a b (z*b) a p) = p
    rw [map_smul,homogeneous_opposite_adjugate_apply,smul_smul,smul_smul]
    change (((s*D^h)⁻¹*s)*D^h) • p = p
    rw [mul_assoc,inv_mul_cancel₀ hU,one_smul]
  · change s • homogeneousRulingChange h a b (z*b) a
      (s' • homogeneousRulingChange h a (-b) (-(z*b)) a p) = p
    rw [map_smul,homogeneous_opposite_apply_adjugate,smul_smul,smul_smul]
    change ((s*(s*D^h)⁻¹)*D^h) • p = p
    rw [show (s*(s*D^h)⁻¹)*D^h = (s*D^h)⁻¹*(s*D^h) by ring,
      inv_mul_cancel₀ hU,one_smul]

theorem homogeneousOppositeTransform_apply (h : ℕ) (z a b s : L)
    (hD : oppositeDet z a b ≠ 0) (hs : s ≠ 0) (p : BinaryForm L h) :
    (homogeneousOppositeTransform h z a b s hD hs p).val =
      s • MvPolynomial.aeval (rulingRows a b (z*b) a) p.val := rfl

end EPI.CobleOppositeRuling
