import EPIPaperISexticOriginalCoblePlaneSexticFrameInputs

/-! On the three actual plane standard opens, the actual multiplication
by the homogeneous sextic sends the negative frame 1/Yᵢ^(6-d) to
the positive frame Yᵢ^d times the actual structure coefficient F/Yᵢ⁶.
The original range 0 ≤ ϖ ≤ 5 is included. No completion or divisor
identification is built into this coefficient calculation. -/
noncomputable section
namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private theorem frac_mul_frame {R : Type u} [CommRing R] {M : Submonoid R}
    (F y : R) (d : ℕ) (hd : d ≤ 6) (z₁ z₆ : M)
    (h₁ : (z₁ : R) = y^(6-d)) (h₆ : (z₆ : R) = y^6) :
    Localization.mk F 1 * Localization.mk 1 z₁ =
      Localization.mk F z₆ * Localization.mk (y^d) (1 : M) := by
  simp only [Localization.mk_mul, mul_one, one_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  rw [h₁,h₆]
  calc
    y^6 * F = (y^(6-d)*y^d)*F := by rw [← pow_add, Nat.sub_add_cancel hd]
    _ = y^(6-d) * (F*y^d) := by ac_rfl

private theorem actualFractions_eq (i : Fin 3) (d : ℕ) (hd : d ≤ 6)
    (x : originalCoblePlaneFrameOpen K i) :
    (Localization.mk (literalSexticImplicitEquation K) 1 : originalCoblePlaneFrameLocal K i x) *
        Localization.mk 1 (originalCoblePlaneFrameDen K i (6-d) x) =
      Localization.mk (literalSexticImplicitEquation K) (originalCoblePlaneFrameDen K i 6 x) *
        Localization.mk ((planeY K i)^d) 1 :=
  @frac_mul_frame (SexticPlanePoly K) (inferInstance : CommRing (SexticPlanePoly K))
    (originalCoblePlaneFrameDenMonoid K i x) (literalSexticImplicitEquation K) (planeY K i)
    d hd (originalCoblePlaneFrameDen K i (6-d) x) (originalCoblePlaneFrameDen K i 6 x) rfl rfl

/-- Both sides evaluate in the true localization at the same original plane point. -/
theorem originalCoblePlaneSexticMul_frame_value (i : Fin 3) (d : ℕ) (hd : d ≤ 6)
    (x : originalCoblePlaneFrameOpen K i) :
    ((originalCoblePlaneSexticMul K (-(↑(6-d) : ℤ))).app (originalCoblePlaneFrameOpen K i)
      (originalCoblePlaneNegativeFrame K i (6-d))).val x =
      (originalCoblePlaneSexticCoefficient K i • originalCoblePlanePositiveFrame K i d).val x := by
  let U := originalCoblePlaneFrameOpen K i
  let v := originalCoblePlaneNegativeFrame K i (6-d)
  let w := originalCoblePlanePositiveFrame K i d
  let a := originalCoblePlaneSexticCoefficient K i
  let R := originalCoblePlaneFrameLocal K i x
  let F : R := Localization.mk (literalSexticImplicitEquation K) 1
  let Fd : R := Localization.mk (literalSexticImplicitEquation K) (originalCoblePlaneFrameDen K i 6 x)
  let vn : R := Localization.mk 1 (originalCoblePlaneFrameDen K i (6-d) x)
  let wp : R := Localization.mk ((planeY K i)^d) 1
  have hv : v.val x = vn := originalCoblePlaneNegativeFrame_value K i (6-d) x
  have hw : w.val x = wp := originalCoblePlanePositiveFrame_value K i d x
  have ha : (a.val x).val = Fd := originalCoblePlaneSexticCoefficient_value K i x
  have hL : ((originalCoblePlaneSexticMul K (-(↑(6-d) : ℤ))).app U v).val x =
      F * v.val x := originalCoblePlaneSexticMul_app K (-(↑(6-d) : ℤ)) U v x
  have hR : (a • w).val x = (a.val x).val * w.val x := Proj.twistingSheaf.smul_apply a w x
  calc
    _ = F * v.val x := hL
    _ = F * vn := congrArg (fun b : R => F * b) hv
    _ = Fd * wp := actualFractions_eq K i d hd x
    _ = (a.val x).val * w.val x := (congrArg₂ (fun a b : R => a * b) ha hw).symm
    _ = _ := hR.symm

end EPIPaperISexticProj
