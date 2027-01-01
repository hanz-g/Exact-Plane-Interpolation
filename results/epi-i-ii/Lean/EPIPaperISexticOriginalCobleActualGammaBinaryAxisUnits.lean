import EPIPaperISexticOriginalCobleOriginalGammaCoframeAxisPuncture
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The literal degree-20 branch product and the original degree-six
plane form are both units, after dehomogenization in the actual
binary coordinate chart, on the two punctured axis patches. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleGammaBranchPolynomialHomogeneous_grade :
    originalCobleGammaBranchPolynomialHomogeneous K ∈ grade K 20 := by
  classical
  let f := fun i : ActualE0BranchIndex => coordX K -
    MvPolynomial.C (originalCobleEulerAllBranchParameter K i) * coordZ K
  have hd : (∑ _ : ActualE0BranchIndex, (1 : ℕ)) = 20 := by
    norm_num [ActualE0BranchIndex,ActualE0PairIndex,Fintype.card_prod]
  have hf (i : ActualE0BranchIndex) : (f i).IsHomogeneous 1 := by
    change (coordX K - MvPolynomial.C (originalCobleEulerAllBranchParameter K i) * coordZ K).IsHomogeneous 1
    exact (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_C_mul_X (originalCobleEulerAllBranchParameter K i) (1 : Fin 2))
  have hh := MvPolynomial.IsHomogeneous.prod Finset.univ f (fun _ : ActualE0BranchIndex => 1)
    (fun i _ => hf i)
  exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hd ▸ hh)

private abbrev S := Proj (grade K)
private abbrev xcoord (i : Fin 2) : Poly K := MvPolynomial.X i
private abbrev U (i : Fin 2) := Proj.basicOpen (grade K) (xcoord K i)

omit [CharZero K] [IsAlgClosed K] in
private theorem xcoord_grade (i : Fin 2) : xcoord K i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

omit [CharZero K] [IsAlgClosed K] in
def originalCobleGammaBinaryHomogeneousCoeff (i : Fin 2) (d : ℕ) (F : Poly K)
    (hF : F ∈ grade K d) (V : (S K).Opens) (hV : V ≤ U K i) : Γ(S K,V) :=
  (S K).presheaf.map (homOfLE hV).op (Proj.awayToSection (grade K) (xcoord K i)
    (Away.mk (grade K) (xcoord_grade K i) d F (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hF)))

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleGammaBinaryHomogeneousCoeff_isUnit (i : Fin 2) (d : ℕ) (F : Poly K)
    (hF : F ∈ grade K d) (V : (S K).Opens) (hV : V ≤ U K i)
    (hVF : V ≤ Proj.basicOpen (grade K) F) :
    IsUnit (originalCobleGammaBinaryHomogeneousCoeff K i d F hF V hV) := by
  let F₀ : Γ(S K,U K i) := Proj.awayToSection (grade K) (xcoord K i)
    (Away.mk (grade K) (xcoord_grade K i) d F (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hF))
  let f : Γ(S K,V) := originalCobleGammaBinaryHomogeneousCoeff K i d F hF V hV
  have hBasic : (S K).basicOpen F₀ = U K i ⊓ Proj.basicOpen (grade K) F :=
    (Proj.basicOpen_awayToSection_mk (𝒜 := grade K) (xcoord_grade K i) d F
      (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hF)).trans (Proj.basicOpen_mul _ _ _)
  have hOpen : (S K).basicOpen f = V := by
    change (S K).basicOpen ((S K).presheaf.map (homOfLE hV).op F₀) = V
    rw [Scheme.basicOpen_res,hBasic]
    exact inf_eq_left.mpr (le_inf hV hVF)
  apply (S K).toRingedSpace.isUnit_of_isUnit_germ V f
  intro x hx
  exact ((S K).mem_basicOpen f x hx).mp
    ((congrArg (fun W => x ∈ W) hOpen).mpr hx)

theorem originalCobleGammaBinaryAxisCoefficients_units (i : Fin 2) (j : Fin 3)
    (V : (S K).Opens) (hV : V ≤ U K i) (hJ : V ≤ Proj.basicOpen (grade K) (forms K j))
    (hP : V ≤ Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K)) :
    IsUnit (originalCobleGammaBinaryHomogeneousCoeff K i 6 (forms K j) (forms_grade K j) V hV) ∧
    IsUnit (originalCobleGammaBinaryHomogeneousCoeff K i 20
      (originalCobleGammaBranchPolynomialHomogeneous K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hV) :=
  ⟨originalCobleGammaBinaryHomogeneousCoeff_isUnit K i 6 (forms K j) (forms_grade K j) V hV hJ,
    originalCobleGammaBinaryHomogeneousCoeff_isUnit K i 20
      (originalCobleGammaBranchPolynomialHomogeneous K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) V hV hP⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
