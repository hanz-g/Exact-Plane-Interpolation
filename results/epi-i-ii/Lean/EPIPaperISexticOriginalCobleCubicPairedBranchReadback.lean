import EPIPaperISexticOriginalCobleCubicThroughOtherNine
import EPICobleOriginalBinaryDehomogeneousDegree

/-! A cubic evaluated at a given original affine node gives both
branches of the same literal [y:1] restriction, differing only by the
nonzero denominator a⁶ of the original plane frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj HomogeneousLocalization
open EPI.CobleOriginalBinaryDehomogeneousDegree
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a := originalCobleEulerAllBranchParameter K
private theorem aUnit (b : ActualE0BranchIndex) : IsUnit (a K b) :=
  isUnit_iff_ne_zero.mpr (EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) b)

private theorem coordinate_on_pair (b : ActualE0BranchIndex) (j : Fin 3) :
    paramAtA (RingHom.id K) (aUnit K b) (chartCoordinates K j) =
      paramAtA (RingHom.id K)
        (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) b.2)
          (chartCoordinates K j) := by
  rcases b with ⟨s,i⟩
  cases s
  · rfl
  · have h := (EPI.Roster.model.pair_affineImageRead_eq
      (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i).symm
    let P := AffineImageRing K
    let T := actualImageFactorRing K
    have hEq (x : P) : paramAtA (RingHom.id K) (aUnit K (true,i)) (T x) =
      paramAtA (RingHom.id K)
        (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i) (T x) :=
      RingHom.congr_fun h x
    have hU : T (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (0 : Fin 2))) = ratioBA K := by
      rw [show T (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (0 : Fin 2))) =
        affinePlaneMap K (MvPolynomial.X (0 : Fin 2)) from
          RingHom.congr_fun (actualImageFactorRing_comp K) _]
      change chartPullback K (planeWrite K (MvPolynomial.X (0 : Fin 2))) = _
      rw [planeWrite, MvPolynomial.aeval_X]
      exact chartPullback_Y1 K
    have hV : T (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (1 : Fin 2))) = ratioCA K := by
      rw [show T (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (1 : Fin 2))) =
        affinePlaneMap K (MvPolynomial.X (1 : Fin 2)) from
          RingHom.congr_fun (actualImageFactorRing_comp K) _]
      change chartPullback K (planeWrite K (MvPolynomial.X (1 : Fin 2))) = _
      rw [planeWrite, MvPolynomial.aeval_X]
      exact chartPullback_Y2 K
    fin_cases j
    · change paramAtA (RingHom.id K) (aUnit K (true,i)) 1 =
        paramAtA (RingHom.id K)
          (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i) 1
      rw [map_one,map_one]
    · change paramAtA (RingHom.id K) (aUnit K (true,i)) (ratioBA K) =
        paramAtA (RingHom.id K)
          (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i) (ratioBA K)
      rw [← hU]
      exact hEq _
    · change paramAtA (RingHom.id K) (aUnit K (true,i)) (ratioCA K) =
        paramAtA (RingHom.id K)
          (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i) (ratioCA K)
      rw [← hV]
      exact hEq _

omit [CharZero K] [IsAlgClosed K] in
private theorem homogeneous_value_scale (x : K) (h : IsUnit x) (j : Fin 3) :
    paramPolynomial (RingHom.id K) x (forms K j) =
      x^2 * paramAtA (RingHom.id K) h (chartCoordinates K j) := by
  let α := paramPolynomial (RingHom.id K) x
  let r := paramAtA (RingHom.id K) h
  have hA : α (formA K) = x^2 := param_A _ _
  fin_cases j
  · change α (formA K) = x^2*r 1
    rw [hA,map_one,mul_one]
  · change α (formB K) = x^2*r (ratioBA K)
    have hB : r (ratioBA K) * α (formA K) = α (formB K) :=
      away_ratio_mul (grade K) α (unitA (RingHom.id K) h)
        (formA_grade K) (by simpa only [one_nsmul] using formB_grade K)
    exact hB.symm.trans (by rw [hA,mul_comm])
  · change α (formC K) = x^2*r (ratioCA K)
    have hC : r (ratioCA K) * α (formA K) = α (formC K) :=
      away_ratio_mul (grade K) α (unitA (RingHom.id K) h)
        (formA_grade K) (by simpa only [one_nsmul] using formC_grade K)
    exact hC.symm.trans (by rw [hA,mul_comm])

omit [CharZero K] [IsAlgClosed K] in
private theorem dehom_eval (x : K) :
    (Polynomial.evalRingHom x).comp (dehom K) = paramPolynomial (RingHom.id K) x := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change Polynomial.eval x (MvPolynomial.eval₂Hom Polynomial.C
      (paramCoords (Polynomial.X : Polynomial K)) (MvPolynomial.C c)) =
        MvPolynomial.eval₂Hom (RingHom.id K) (paramCoords x) (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, Polynomial.eval_C]
    rfl
  · intro j
    fin_cases j
    · change Polynomial.eval x (dehom K (coordX K)) = paramPolynomial (RingHom.id K) x (coordX K)
      simp only [dehom,param_X,Polynomial.eval_X]
    · change Polynomial.eval x (dehom K (coordZ K)) = paramPolynomial (RingHom.id K) x (coordZ K)
      simp only [dehom,param_Z,Polynomial.eval_one]

abbrev originalCobleCubicDehomPullback (p : planeGrade K 3) :=
  dehom K (literalSexticSubstitution K p.val)

theorem original_cubic_evaluate_same_original_branch (p : planeGrade K 3)
    (b : ActualE0BranchIndex) :
    (originalCobleCubicDehomPullback K p).eval (a K b) =
      (a K b)^6 * originalCobleCubicAtNode K b.2 p.val := by
  let x := a K b
  let α := paramPolynomial (RingHom.id K) x
  let q := p.val
  let s := fun j : Fin 3 => paramAtA (RingHom.id K) (aUnit K b) (chartCoordinates K j)
  let s₀ := fun j : Fin 3 => paramAtA (RingHom.id K)
    (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) b.2)
      (chartCoordinates K j)
  have hRead : Polynomial.eval x (dehom K (literalSexticSubstitution K q)) =
      α (literalSexticSubstitution K q) :=
    RingHom.congr_fun (dehom_eval K x) (literalSexticSubstitution K q)
  have hc : α.comp MvPolynomial.C = RingHom.id K := by
    apply RingHom.ext
    intro c
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hS : (fun j : Fin 3 => α (forms K j)) = x^2 • s := funext (homogeneous_value_scale K x (aUnit K b))
  have hs : s = s₀ := funext (coordinate_on_pair K b)
  have hHom : q.IsHomogeneous 3 := p.property
  calc
    _ = α (literalSexticSubstitution K q) := hRead
    _ = q.eval (x^2 • s₀) := by
      change α (MvPolynomial.eval₂Hom MvPolynomial.C (forms K) q) = _
      rw [MvPolynomial.map_eval₂Hom,hc,hS,hs]
      rfl
    _ = (x^2)^3 * q.eval s₀ := hHom.eval_smul _ _
    _ = _ := congrArg (fun s : K => s * q.eval s₀) (pow_mul x 2 3).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
