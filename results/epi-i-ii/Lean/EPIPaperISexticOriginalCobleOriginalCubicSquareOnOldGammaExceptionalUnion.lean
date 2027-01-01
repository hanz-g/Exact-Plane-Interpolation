import EPIPaperISexticOriginalCobleCubicSquareFrameFromActualUnionCoverage
import EPIPaperISexticOriginalCobleCubicSquareActualUnionPointCoverage
import EPIPaperISexticOriginalCobleCubicSameChosenFinitePuncture

/-! §13.3 original cubic square on actual Γ∪E_i: one chosen cubic
through the other nine original nodes, its original omitted value,
and the same F/C² native frame and literal closed pullback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i

theorem original_coble_same_chosen_cubic_omitted_node_value_ne_zero
    (i : ActualE0PairIndex) (p : planeGrade K 3) (k : K) (hk : k ≠ 0)
    (hp : originalCobleCubicDehomPullback K p = Polynomial.C k * originalCobleCubicOtherBranchProduct K i) :
    originalCobleCubicAtNode K i p.val ≠ 0 := by
  classical
  let b : ActualE0BranchIndex := (false,i)
  let y := originalCobleEulerAllBranchParameter K b
  have hy : ∀ q ∈ originalCobleCubicOtherBranches i, y ≠ originalCobleEulerAllBranchParameter K q := by
    intro q hq he
    have hq0 : q.2 ≠ i := by
      unfold originalCobleCubicOtherBranches at hq
      exact (Finset.mem_erase.mp (Finset.mem_product.mp hq).2).1
    have heq : b = q := twenty_squares K (congrArg (fun z : K => z^2) he)
    exact hq0 (congrArg Prod.snd heq.symm)
  have hn := original_same_exact_cubic_nonzero_outside_its_other_eighteen K i p k y hk hp hy
  intro hv
  apply hn
  exact (original_cubic_evaluate_same_original_branch K p b).trans
    ((congrArg (fun z : K => y^6*z) hv).trans (mul_zero _))

theorem original_coble_single_cubic_square_trivialises_on_actual_Gamma_union_Ei
    (i : Fin 10) :
    ∃ (p : planeGrade K 3) (k : K), k ≠ 0 ∧
      originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val ≠ 0 ∧
      originalCobleCubicDehomPullback K p =
        Polynomial.C k * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i) ∧
      let U := originalCobleOldCubicFrameNeighbourhood K i p
      let F := originalCobleOldSexticPulledArrow K
      let G := (D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K p
      ∃ (a : Z K i ⟶ U.toScheme) (ha : a ≫ U.ι = j K i)
        (e : (O (Y K)).restrict U.ι ≅ ((D K i).sheaf).restrict U.ι)
        (eZ : O (Z K i) ≅ (pullback (j K i)).obj ((D K i).sheaf)),
        e.hom ≫ (restrictFunctor U.ι).map G = (restrictFunctor U.ι).map F ∧
        eZ = originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e := by
  obtain ⟨p,k,hk,hp⟩ := original_cubic_pulls_back_to_exact_other_eighteen_linear_factors K
    (originalCobleFinTenOrder i)
  have hc := original_coble_same_chosen_cubic_omitted_node_value_ne_zero K
    (originalCobleFinTenOrder i) p k hk hp
  exact ⟨p,k,hk,hc,hp,original_coble_old_cubic_common_frame_descends_to_original_Gamma_union_Ei K i p
    (original_coble_old_actual_Gamma_Ei_union_is_covered_by_same_cubic_good_affines K i p k hk hc hp)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
