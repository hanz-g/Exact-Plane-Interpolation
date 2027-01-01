import EPIPaperISexticOriginalCobleGammaP20AStructuralReadback
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! Same binary normalization: the actual A open and the
nonvanishing P20 patch inside the actual old puncture cover.
On that second open the actual old marked ideal is the unit ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleGammaBinaryToOld :=
  (originalCobleStrictTransformIsoSource K).inv ≫ originalCobleActualStrictTransformInclusion K

abbrev originalCobleGammaBinaryP20PuncturedOpen : (Proj (grade K)).Opens :=
  Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K) ⊓
    (originalCobleGammaBinaryToOld K) ⁻¹ᵁ originalCobleOldDensePuncture K

theorem original_Coble_Gamma_binary_A_and_P20_old_punctured_cover :
    Proj.basicOpen (grade K) (formA K) ⊔ originalCobleGammaBinaryP20PuncturedOpen K = ⊤ := by
  apply top_unique
  intro x _
  by_cases hA : x ∈ Proj.basicOpen (grade K) (formA K)
  · exact Or.inl hA
  · have cov : (⨆ q : Fin 2, Proj.basicOpen (grade K) (MvPolynomial.X q)) = ⊤ :=
      Proj.iSup_basicOpen_eq_top (grade K) (MvPolynomial.X : Fin 2 → Poly K)
        (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
    have hx : x ∈ ⨆ q : Fin 2, Proj.basicOpen (grade K) (MvPolynomial.X q) :=
      cov.ge (Opens.mem_top x)
    obtain ⟨q,hq⟩ := Opens.mem_iSup.mp hx
    have hP : x ∈ Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K) := by
      fin_cases q
      · rcases originalCobleGammaBinaryCover_infinite_axis K hq with ha | hb
        · exact (hA ha).elim
        · exact hb.2
      · rcases originalCobleGammaBinaryCover_finite_axis K hq with ha | hb
        · exact (hA ha).elim
        · exact hb.2
    let e := originalCobleStrictTransformIsoSource K
    let z := e.inv x
    have he : e.hom z = x :=
      congrArg (fun f : Proj (grade K) ⟶ Proj (grade K) => f x) e.inv_hom_id
    have hz : z ∉ e.hom ⁻¹ᵁ Proj.basicOpen (grade K) (formA K) := by
      intro hh
      change e.hom z ∈ Proj.basicOpen (grade K) (formA K) at hh
      exact hA (he ▸ hh)
    exact Or.inr ⟨hP,originalCobleGammaOutsideA_lies_old_puncture K z hz⟩

theorem original_Coble_Gamma_binary_old_ideal_unit_on_P20_puncture
    (V : (Proj (grade K)).Opens) (hV : V ≤ originalCobleGammaBinaryP20PuncturedOpen K) :
    ((originalCobleOldExceptionalIdeal K).comap (originalCobleGammaBinaryToOld K)).sections V = ⊤ := by
  let I := (originalCobleOldExceptionalIdeal K).comap (originalCobleGammaBinaryToOld K)
  have hC : I.support.compl =
      (originalCobleGammaBinaryToOld K) ⁻¹ᵁ originalCobleOldDensePuncture K :=
    (compl_support_comap (originalCobleOldExceptionalIdeal K) (originalCobleGammaBinaryToOld K)).trans
      (congrArg (fun U : (OriginalCobleGluedOldArm K).Opens =>
        (originalCobleGammaBinaryToOld K) ⁻¹ᵁ U) (originalCobleOldExceptional_complement K))
  have hOne : (1 : Γ(Proj (grade K),V)) ∈ I.sections V :=
    (one_mem_sections_iff_le_support_compl I V).mpr ((hV.trans inf_le_right).trans hC.ge)
  exact Ideal.eq_top_of_isUnit_mem (I.sections V) hOne isUnit_one

end EPIPaperISexticProj.E0AlgebraicSpecialization
