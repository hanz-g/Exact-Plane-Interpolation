import EPIPaperISexticOriginalCoblePlaneSexticFrameValue
import EPIPaperISexticOriginalCoblePlanePositiveFrameOn

/-! The same native multiplication by F, with the target twist
reindexed by 6-(6-d)=d, and the actual frame equation on subopens. -/
noncomputable section
namespace EPIPaperISexticProj

open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private theorem originalCobleFrameDegree (d : ℕ) (hd : d ≤ 6) :
    (6 : ℤ) + -(↑(6-d) : ℤ) = (d : ℤ) := by
  rw [Int.ofNat_sub hd]
  omega

private theorem regrade_app_value (V : (Proj (planeGrade K)).Opens) {m n : ℤ}
    (h : m = n) (s : Γ(Proj.twistingSheaf (planeGrade K) m, V)) (x : V) :
    ((eqToHom (congrArg (fun e : ℤ => Proj.twistingSheaf (planeGrade K) e) h)).app V s).val x =
      s.val x := by
  subst n
  rfl

/-- The very same multiplication by F, with target degree d written
as the original positive twist. -/
def originalCoblePlaneSexticMulToPositive (d : ℕ) (hd : d ≤ 6) :
    Proj.twistingSheaf (planeGrade K) (-(↑(6-d) : ℤ)) ⟶
      Proj.twistingSheaf (planeGrade K) (d : ℤ) :=
  originalCoblePlaneSexticMul K (-(↑(6-d) : ℤ)) ≫
    eqToHom (congrArg (fun e : ℤ => Proj.twistingSheaf (planeGrade K) e)
      (originalCobleFrameDegree d hd))

theorem originalCoblePlaneSexticMulToPositive_app_value (d : ℕ) (hd : d ≤ 6)
    (V : (Proj (planeGrade K)).Opens)
    (s : Γ(Proj.twistingSheaf (planeGrade K) (-(↑(6-d) : ℤ)), V)) (x : V) :
    ((originalCoblePlaneSexticMulToPositive K d hd).app V s).val x =
      Localization.mk (literalSexticImplicitEquation K) 1 * s.val x :=
  (regrade_app_value K V (originalCobleFrameDegree d hd)
    ((originalCoblePlaneSexticMul K (-(↑(6-d) : ℤ))).app V s) x).trans
    (originalCoblePlaneSexticMul_app K (-(↑(6-d) : ℤ)) V s x)

theorem originalCoblePlaneSexticMulToPositive_app_injective (d : ℕ) (hd : d ≤ 6)
    (V : (Proj (planeGrade K)).Opens) :
    Function.Injective ((originalCoblePlaneSexticMulToPositive K d hd).app V) := by
  intro s t ht
  apply originalCoblePlaneSexticMul_app_injective K (-(↑(6-d) : ℤ)) V
  apply Proj.twistingSheaf.ext
  intro x
  let g := originalCoblePlaneSexticMul K (-(↑(6-d) : ℤ))
  let q := originalCoblePlaneSexticMulToPositive K d hd
  have hs : (q.app V s).val x = (g.app V s).val x :=
    regrade_app_value K V (originalCobleFrameDegree d hd) (g.app V s) x
  have hT : (q.app V t).val x = (g.app V t).val x :=
    regrade_app_value K V (originalCobleFrameDegree d hd) (g.app V t) x
  exact hs.symm.trans ((congrArg (fun z : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V) =>
    z.val x) ht).trans hT)

abbrev originalCoblePlaneSexticCoefficientOn (i : Fin 3)
    (V : (Proj (planeGrade K)).Opens) (hV : V ≤ originalCoblePlaneFrameOpen K i) :
    Γ(Proj (planeGrade K), V) :=
  (Proj (planeGrade K)).presheaf.map (homOfLE hV).op (originalCoblePlaneSexticCoefficient K i)

theorem originalCoblePlaneSexticMulToPositive_frame (i : Fin 3) (d : ℕ) (hd : d ≤ 6)
    (V : (Proj (planeGrade K)).Opens) (hV : V ≤ originalCoblePlaneFrameOpen K i) :
    (originalCoblePlaneSexticMulToPositive K d hd).app V
        (originalCobleNegativeFrameOn K i (6-d) V hV) =
      originalCoblePlaneSexticCoefficientOn K i V hV • originalCoblePositiveFrameOn K i d V hV := by
  apply Proj.twistingSheaf.ext
  intro x
  let U := originalCoblePlaneFrameOpen K i
  let f : V ⟶ U := homOfLE hV
  let y : U := ⟨x.val,hV x.property⟩
  let q := originalCoblePlaneSexticMulToPositive K d hd
  let v := originalCoblePlaneNegativeFrame K i (6-d)
  let w := originalCoblePlanePositiveFrame K i d
  let a := originalCoblePlaneSexticCoefficient K i
  have hNat : q.app V (originalCobleNegativeFrameOn K i (6-d) V hV) =
      (Proj.twistingSheaf (planeGrade K) (d : ℤ)).presheaf.map f.op (q.app U v) :=
    q.mapPresheaf.naturality_apply f.op v
  have hTop : (q.app U v).val y = (a • w).val y :=
    (regrade_app_value K U (originalCobleFrameDegree d hd)
      ((originalCoblePlaneSexticMul K (-(↑(6-d) : ℤ))).app U v) y).trans
      (originalCoblePlaneSexticMul_frame_value K i d hd y)
  have hRes : (a • w).val y =
      (originalCoblePlaneSexticCoefficientOn K i V hV • originalCoblePositiveFrameOn K i d V hV).val x :=
    (Proj.twistingSheaf.res_apply f (a • w) x).symm.trans
      (congrArg (fun z : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V) => z.val x)
        ((Proj.twistingSheaf (planeGrade K) (d : ℤ)).val.map_smul f.op a w))
  calc
    _ = ((Proj.twistingSheaf (planeGrade K) (d : ℤ)).presheaf.map f.op (q.app U v)).val x :=
      congrArg (fun z : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V) => z.val x) hNat
    _ = (q.app U v).val y := Proj.twistingSheaf.res_apply f (q.app U v) x
    _ = (a • w).val y := hTop
    _ = _ := hRes

end EPIPaperISexticProj
