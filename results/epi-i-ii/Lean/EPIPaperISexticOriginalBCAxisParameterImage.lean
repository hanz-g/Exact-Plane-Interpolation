import EPIPaperISexticOriginalBCAxisRigidity

/-! The two actual parameters [1:0] and [0:1] map to the original Q-axis
points. Affine chart comparison is by the literal coefficient and ratios. -/
noncomputable section
open HomogeneousLocalization AlgebraicGeometry CategoryTheory
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def originalAxisParameterCoord (i : Fin 3) (j : Fin 2) : K :=
  if j = (if i = 1 then 0 else 1) then 1 else 0

def originalAxisParameterEval (i : Fin 3) : Poly K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (originalAxisParameterCoord K i)

theorem originalAxisParameterEval_forms (i : Fin 3) (hi : i ≠ 0) (j : Fin 3) :
    originalAxisParameterEval K i (forms K j) = (if j = i then 1 else 0) := by
  rcases ((show ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 by decide) i) with rfl | rfl | rfl
  · exact (hi rfl).elim
  · rcases ((show ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 by decide) j) with rfl | rfl | rfl
    · simp [originalAxisParameterEval, originalAxisParameterCoord, forms_0, formA, coordX, coordZ]
    · simp [originalAxisParameterEval, originalAxisParameterCoord, forms_1, formB, coordX, coordZ]
    · simp [originalAxisParameterEval, originalAxisParameterCoord, forms_2, formC, coordX, coordZ]
  · rcases ((show ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 by decide) j) with rfl | rfl | rfl
    · simp [originalAxisParameterEval, originalAxisParameterCoord, forms_0, formA, coordX, coordZ]
    · simp [originalAxisParameterEval, originalAxisParameterCoord, forms_1, formB, coordX, coordZ]
    · simp [originalAxisParameterEval, originalAxisParameterCoord, forms_2, formC, coordX, coordZ]

private theorem originalAxisParameterEval_den (i : Fin 3) (hi : i ≠ 0) :
    originalAxisParameterEval K i (forms K i) = 1 :=
  (originalAxisParameterEval_forms K i hi i).trans (ite_eq_left rfl)

private theorem originalAxisParameterUnit (i : Fin 3) (hi : i ≠ 0) :
    IsUnit (originalAxisParameterEval K i (forms K i)) :=
  (originalAxisParameterEval_den K i hi).symm ▸ isUnit_one

def originalAxisParameterRead (i : Fin 3) (hi : i ≠ 0) : FormChart K i →+* K :=
  Away.lift (grade K) (originalAxisParameterEval K i) (originalAxisParameterUnit K i hi)

private theorem originalAxisParameterRead_coeff (i : Fin 3) (hi : i ≠ 0) (c : K) :
    originalAxisParameterRead K i hi (algebraMap K (FormChart K i) c) = c := by
  change Away.lift (grade K) (originalAxisParameterEval K i) (originalAxisParameterUnit K i hi)
    (algebraMap (grade K 0) (FormChart K i) (algebraMap K (grade K 0) c)) = c
  rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact MvPolynomial.eval₂Hom_C _ _ _

private theorem originalAxisParameterRead_ratio (i : Fin 3) (hi : i ≠ 0) (j : Fin 3) :
    originalAxisParameterRead K i hi (formRatio K i j) = (if j = i then 1 else 0) := by
  have hu : (originalAxisParameterUnit K i hi).unit = 1 :=
    Units.ext ((IsUnit.unit_spec (originalAxisParameterUnit K i hi)).trans
      (originalAxisParameterEval_den K i hi))
  unfold originalAxisParameterRead formRatio
  rw [Away.lift_mk, hu, one_pow, inv_one]
  change originalAxisParameterEval K i (forms K j) * ((1 : Kˣ) : K) =
    (if j = i then 1 else 0)
  have hcoe : ((1 : Kˣ) : K) = (1 : K) := rfl
  exact ((congrArg (fun z : K => originalAxisParameterEval K i (forms K j) * z) hcoe).trans
    (mul_one (originalAxisParameterEval K i (forms K j)))).trans
    (originalAxisParameterEval_forms K i hi j)

/-- Evaluation of the literal chart pullback in the same original
parameter, not a chosen isomorphic residue of an abstract branch. -/
def originalQAxisFromParameter (i : Fin 3) (hi : i ≠ 0) :
    LiteralSexticNamedTargetChart K i →+* K :=
  (originalAxisParameterRead K i hi).comp (literalSexticQuotientChartPullback K i)

theorem originalQAxisFromParameter_write (i : Fin 3) (hi : i ≠ 0) :
    (originalQAxisFromParameter K i hi).comp (originalQAxisWrite K i) =
      originalQAxisUnitEval K i := by
  let e := originalAxisParameterRead K i hi
  let g := literalPullback K i
  let w := normMap K i
  have h (a : SexticPlanePoly K) :
      ((originalQAxisFromParameter K i hi).comp (originalQAxisWrite K i)) a = e (g (w a)) :=
    congrArg e (RingHom.congr_fun (literalSexticQuotientChartPullback_comp K i) (w a))
  apply MvPolynomial.ringHom_ext
  · intro c
    have hw : w (MvPolynomial.C c) = algebraMap K (PlaneChart K i) c := w.commutes c
    have he : e (g (w (MvPolynomial.C c))) = c := by
      rw [hw]
      change originalAxisParameterRead K i hi
        (literalPullback K i (algebraMap K (PlaneChart K i) c)) = c
      rw [literalPullback_coeff_exact]
      exact originalAxisParameterRead_coeff K i hi c
    have hc : originalQAxisUnitEval K i (MvPolynomial.C c) = c := MvPolynomial.eval₂Hom_C _ _ _
    exact (h (MvPolynomial.C c)).trans (he.trans hc.symm)
  · intro j
    have hw : w (MvPolynomial.X j) = literalTargetRatio K i j :=
      (MvPolynomial.aeval_X (EPIPaperISexticChartNorm.awayXRatio (R := K) i) j).trans rfl
    have he : e (g (w (MvPolynomial.X j))) = (if j = i then 1 else 0) := by
      rw [hw]
      change originalAxisParameterRead K i hi (literalPullback K i (literalTargetRatio K i j)) = _
      rw [literalPullback_ratio_exact]
      exact originalAxisParameterRead_ratio K i hi j
    exact (h (MvPolynomial.X j)).trans (he.trans (originalQAxisUnitEval_X K i j).symm)

def originalQAxisParameterPrime (i : Fin 3) (hi : i ≠ 0) :
    PrimeSpectrum (LiteralSexticNamedTargetChart K i) :=
  ⟨(originalQAxisFromParameter K i hi).ker,
    RingHom.ker_isPrime (originalQAxisFromParameter K i hi)⟩

def originalQAxisParameterPoint (i : Fin 3) (hi : i ≠ 0) : LiteralSexticQuotientProj K :=
  originalQAxisChartInclusion K i (originalQAxisParameterPrime K i hi)

theorem originalQAxisParameterPoint_inOwnChart (i : Fin 3) (hi : i ≠ 0) :
    originalQAxisParameterPoint K i hi ∈ literalOriginalAbsStdOpen K i := by
  rw [← originalQAxisChartInclusion_opensRange K i]
  exact ⟨originalQAxisParameterPrime K i hi, rfl⟩

theorem originalQAxisParameterPoint_notInOtherChart (i : Fin 3) (hi : i ≠ 0)
    (j : Fin 3) (hj : j ≠ i) :
    originalQAxisParameterPoint K i hi ∉ literalOriginalAbsStdOpen K j := by
  apply (originalQAxisChartInclusion_ratio_mem_iff K i j (originalQAxisParameterPrime K i hi)).mpr
  apply RingHom.mem_ker.mpr
  have h := RingHom.congr_fun (originalQAxisFromParameter_write K i hi) (MvPolynomial.X j)
  exact h.trans ((originalQAxisUnitEval_X K i j).trans (ite_eq_right hj))

/-- The two literal source field-valued points on their original charts. -/
def originalAxisParameterFieldPoint (i : Fin 3) (hi : i ≠ 0) :
    Spec (CommRingCat.of K) ⟶ Proj (grade K) :=
  Spec.map (CommRingCat.ofHom (originalAxisParameterRead K i hi)) ≫
    literalSourceChartInclusion K i

def originalQAxisParameterFieldPoint (i : Fin 3) (hi : i ≠ 0) :
    Spec (CommRingCat.of K) ⟶ LiteralSexticQuotientProj K :=
  Spec.map (CommRingCat.ofHom (originalQAxisFromParameter K i hi)) ≫
    originalQAxisChartInclusion K i

theorem originalAxisParameterFieldPoint_maps_to_Q (i : Fin 3) (hi : i ≠ 0) :
    originalAxisParameterFieldPoint K i hi ≫ literalSexticOriginalToQuotient K =
      originalQAxisParameterFieldPoint K i hi := by
  let r := CommRingCat.ofHom (originalAxisParameterRead K i hi)
  let f := CommRingCat.ofHom (literalSexticQuotientChartPullback K i)
  let s := literalSourceChartInclusion K i
  let Q := literalSexticOriginalToQuotient K
  let j := originalQAxisChartInclusion K i
  have h₀ : (Spec.map r ≫ s) ≫ Q = Spec.map r ≫ (s ≫ Q) := Category.assoc _ _ _
  have h₁ : Spec.map r ≫ (s ≫ Q) = Spec.map r ≫ (Spec.map f ≫ j) :=
    congrArg (fun h => Spec.map r ≫ h) (literalSexticOriginalToQuotient_chart K i)
  have h₂ : Spec.map r ≫ (Spec.map f ≫ j) = (Spec.map r ≫ Spec.map f) ≫ j :=
    (Category.assoc _ _ _).symm
  have h₃ : (Spec.map r ≫ Spec.map f) ≫ j = Spec.map (f ≫ r) ≫ j :=
    congrArg (fun h => h ≫ j) (Spec.map_comp f r).symm
  exact h₀.trans (h₁.trans (h₂.trans h₃))

theorem originalQAxisPoint_eq_parameter (i : Fin 3) (hi : i ≠ 0)
    (x : LiteralSexticQuotientProj K) (hx : x ∈ literalOriginalAbsStdOpen K i)
    (hx' : ∀ j : Fin 3, j ≠ i → x ∉ literalOriginalAbsStdOpen K j) :
    x = originalQAxisParameterPoint K i hi :=
  originalQAxisPoint_unique K i x (originalQAxisParameterPoint K i hi)
    hx (originalQAxisParameterPoint_inOwnChart K i hi) hx'
    (originalQAxisParameterPoint_notInOtherChart K i hi)

end EPIPaperISexticProj
