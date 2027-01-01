import EPIPaperISexticOriginalCoblePlaneSexticFrameInputs

/-! The actual positive frame of the original plane twist on a subopen
of D₊(Yᵢ), with its native structure-sheaf coefficient. -/
noncomputable section
namespace EPIPaperISexticProj

open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev originalCoblePositiveFrameOn (i : Fin 3) (d : ℕ)
    (V : (Proj (planeGrade K)).Opens) (hV : V ≤ originalCoblePlaneFrameOpen K i) :
    Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V) :=
  (Proj.twistingSheaf (planeGrade K) (d : ℤ)).presheaf.map (homOfLE hV).op
    (originalCoblePlanePositiveFrame K i d)

abbrev originalCobleNegativeFrameOn (i : Fin 3) (d : ℕ)
    (V : (Proj (planeGrade K)).Opens) (hV : V ≤ originalCoblePlaneFrameOpen K i) :
    Γ(Proj.twistingSheaf (planeGrade K) (-(d : ℤ)), V) :=
  (Proj.twistingSheaf (planeGrade K) (-(d : ℤ))).presheaf.map (homOfLE hV).op
    (originalCoblePlaneNegativeFrame K i d)

private theorem inverse_fractions {R : Type u} [CommRing R] {M : Submonoid R} (z : M) :
    Localization.mk 1 z * Localization.mk (z : R) (1 : M) = 1 := by
  rw [Localization.mk_mul, one_mul, mul_one]
  calc
    Localization.mk (z : R) z = Localization.mk 1 (1 : M) := by
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      simp
    _ = 1 := by rw [Localization.mk_one_eq_algebraMap, map_one]

theorem originalCoblePlaneFrameOn_inverse_value (i : Fin 3) (d : ℕ)
    (V : (Proj (planeGrade K)).Opens) (hV : V ≤ originalCoblePlaneFrameOpen K i) (x : V) :
    (originalCobleNegativeFrameOn K i d V hV).val x *
      (originalCoblePositiveFrameOn K i d V hV).val x = 1 := by
  let y : originalCoblePlaneFrameOpen K i := ⟨x.val, hV x.property⟩
  let z := originalCoblePlaneFrameDen K i d y
  let R := originalCoblePlaneFrameLocal K i y
  have hN : (originalCobleNegativeFrameOn K i d V hV).val x = (Localization.mk 1 z : R) :=
    (Proj.twistingSheaf.res_apply (homOfLE hV) (originalCoblePlaneNegativeFrame K i d) x).trans
      (originalCoblePlaneNegativeFrame_value K i d y)
  have hP : (originalCoblePositiveFrameOn K i d V hV).val x =
      (Localization.mk (z : SexticPlanePoly K) 1 : R) :=
    (Proj.twistingSheaf.res_apply (homOfLE hV) (originalCoblePlanePositiveFrame K i d) x).trans
      (originalCoblePlanePositiveFrame_value K i d y)
  exact (congrArg₂ (fun a b : R => a*b) hN hP).trans (inverse_fractions z)

private def regrade (V : (Proj (planeGrade K)).Opens) {m n : ℤ} (h : m = n)
    (s : Γ(Proj.twistingSheaf (planeGrade K) m, V)) :
    Γ(Proj.twistingSheaf (planeGrade K) n, V) :=
  match h with
  | rfl => s

private theorem regrade_value (V : (Proj (planeGrade K)).Opens) {m n : ℤ} (h : m = n)
    (s : Γ(Proj.twistingSheaf (planeGrade K) m, V)) (x : V) :
    (regrade K V h s).val x = s.val x := by
  cases h
  rfl

/-- The coefficient of a section in the original positive frame is its
product with the original reciprocal frame, read in the native O(0). -/
def originalCoblePlaneFrameOn_coefficient (i : Fin 3) (d : ℕ)
    (V : (Proj (planeGrade K)).Opens) (hV : V ≤ originalCoblePlaneFrameOpen K i)
    (s : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V)) :
    Γ(Proj (planeGrade K), V) :=
  (Proj.sectionsLinearEquivTwistingSheafZero (planeGrade K) V).symm
    (regrade K V (add_neg_cancel (d : ℤ))
      (Proj.twistingSheaf.mul (planeGrade K) V (d : ℤ) (-(d : ℤ)) s
        (originalCobleNegativeFrameOn K i d V hV)))

theorem originalCoblePlaneFrameOn_coefficient_value (i : Fin 3) (d : ℕ)
    (V : (Proj (planeGrade K)).Opens) (hV : V ≤ originalCoblePlaneFrameOpen K i)
    (s : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V)) (x : V) :
    ((originalCoblePlaneFrameOn_coefficient K i d V hV s).val x).val =
      s.val x * (originalCobleNegativeFrameOn K i d V hV).val x := by
  let t := originalCobleNegativeFrameOn K i d V hV
  let z := Proj.twistingSheaf.mul (planeGrade K) V (d : ℤ) (-(d : ℤ)) s t
  let h : (d : ℤ) + -(d : ℤ) = 0 := add_neg_cancel (d : ℤ)
  calc
    _ = (regrade K V h z).val x :=
      Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val (𝒜 := planeGrade K) V
        (regrade K V h z) x
    _ = z.val x := regrade_value K V h z x
    _ = _ := Proj.twistingSheaf.mul_apply s t x

theorem originalCoblePlaneFrameOn_reconstruct (i : Fin 3) (d : ℕ)
    (V : (Proj (planeGrade K)).Opens) (hV : V ≤ originalCoblePlaneFrameOpen K i)
    (s : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V)) :
    originalCoblePlaneFrameOn_coefficient K i d V hV s •
      originalCoblePositiveFrameOn K i d V hV = s := by
  apply Proj.twistingSheaf.ext
  intro x
  rw [Proj.twistingSheaf.smul_apply, originalCoblePlaneFrameOn_coefficient_value, mul_assoc,
    originalCoblePlaneFrameOn_inverse_value, mul_one]

end EPIPaperISexticProj
