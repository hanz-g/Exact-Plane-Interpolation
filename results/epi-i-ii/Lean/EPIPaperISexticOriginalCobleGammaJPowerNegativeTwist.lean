import EPIPaperISexticOriginalCobleGammaJPowerAxisEquation
import EPIProjSignedHomogeneousShiftPower

/-! On the actual binary normalization of the original closed Gamma,
every genuine power of the old exceptional image ideal is the native
negative twist of degree -20t. The actual original inclusion is literal
multiplication by P20^t; this does not reprove the ambient closed pullback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := Proj (grade K)
private abbrev J := originalCobleGammaBinaryOldIdeal K
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K

private theorem powerGrade (t : ℕ) : (P K)^t ∈ grade K (20*t) := by
  have h : (P K)^t ∈ grade K (t • (20 : ℕ)) :=
    SetLike.pow_mem_graded t (originalCobleGammaBranchPolynomialHomogeneous_grade K)
  exact ((Nat.nsmul_eq_mul t 20).trans (Nat.mul_comm t 20)) ▸ h

def originalCobleGammaP20PowerToStructure (t : ℕ) :
    Proj.twistingSheaf (grade K) (-((20*t : ℕ) : ℤ)) ⟶ SheafOfModules.unit (X K).ringCatSheaf :=
  negativeHomogeneousMultiplication (grade K) ((P K)^t) (powerGrade K t)

private theorem original_power_range_on_axis (t : ℕ) (U : (X K).affineOpens)
    (f : Poly K) (hf : f ∈ grade K 1) (hU : U.val ≤ Proj.basicOpen (grade K) f) :
    Function.Injective ((originalCobleGammaP20PowerToStructure K t).app U.val) ∧
      Set.range ((originalCobleGammaP20PowerToStructure K t).app U.val) =
        (((J K)^t).sections U.val : Set Γ(X K,U.val)) := by
  let T := 20*t
  let c := (originalCobleGammaJDegreeOneCoeff K U.val f hf hU)^t
  let hP := powerGrade K t
  have hD : U.val ≤ Proj.basicOpen (grade K) (f^T) :=
    fun x hx hn => hU hx (x.isPrime.mem_of_pow_mem T hn)
  have hfD : f^T ∈ grade K T := by
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded T hf
  have hc : negativeHomogeneousActualChartCoeff (grade K) hfD hD ((P K)^t) hP = c :=
    (actual_powered_denominator_section (grade K) hf hfD hP U.val hD hU).trans
      (signedHomogeneousChartCoeff_pow (grade K) (P K)
        (originalCobleGammaBranchPolynomialHomogeneous_grade K) hf U.val hU t hP)
  obtain ⟨hReg,hJ⟩ :=
    original_Coble_Gamma_J_power_principal_on_actual_degree_one_chart K U f hf hU t
  have hReg' : IsRegular (negativeHomogeneousActualChartCoeff (grade K) hfD hD ((P K)^t) hP) :=
    hc.symm ▸ hReg
  have hs : (((J K)^t).sections U.val : Set Γ(X K,U.val)) =
      (Ideal.span (Set.singleton c) : Set Γ(X K,U.val)) :=
    congrArg (fun I : Ideal Γ(X K,U.val) => (I : Set Γ(X K,U.val)))
      ((((J K)^t).sections_eq_ideal U).trans hJ)
  refine ⟨negativeHomogeneousMultiplication_inj_on_actual_chart (grade K) hfD hD ((P K)^t) hP hReg',?_⟩
  exact (negativeHomogeneousMultiplication_range_on_actual_chart (grade K) hfD hD ((P K)^t) hP).trans
    ((congrArg (fun a : Γ(X K,U.val) => (Ideal.span (Set.singleton a) : Set Γ(X K,U.val))) hc).trans hs.symm)

theorem actual_original_Coble_binary_J_power_is_negative_twist_over_structure (t : ℕ) :
    ∃ e : Proj.twistingSheaf (grade K) (-((20*t : ℕ) : ℤ)) ≅ ((J K)^t).sheaf,
      e.hom ≫ ((J K)^t).sheafι = originalCobleGammaP20PowerToStructure K t := by
  refine EPI.NativeSameIdealFromCofinalImage.native_same_ideal_iso_of_cofinal_range ((J K)^t)
    (originalCobleGammaP20PowerToStructure K t) ?_
  intro T x
  let g : Fin 2 → Poly K := MvPolynomial.X
  have cover : (⨆ i : Fin 2, Proj.basicOpen (grade K) (g i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade K) g (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cover.ge (Opens.mem_top x.val))
  let Q := T ⊓ Proj.basicOpen (grade K) (g i)
  have hx : x.val ∈ Q := ⟨x.property,hi⟩
  obtain ⟨U,hAff,hxU,hSub⟩ := exists_isAffineOpen_mem_and_subset hx
  let V : (X K).affineOpens := ⟨U,hAff⟩
  have hV : V.val ≤ Proj.basicOpen (grade K) (g i) := hSub.trans inf_le_right
  have hg : g i ∈ grade K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)
  obtain ⟨hm,hR⟩ := original_power_range_on_axis K t V (g i) hg hV
  exact ⟨U,homOfLE (hSub.trans inf_le_left),hxU,hm,hR⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
