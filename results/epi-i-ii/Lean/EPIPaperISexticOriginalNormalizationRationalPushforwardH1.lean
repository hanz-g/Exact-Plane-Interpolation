import EPIPaperISexticOriginalAbsoluteNormalizationModuleSequence
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.Topology.Sheaves.Flasque

/-! Degree-one acyclicity for a flasque additive sheaf, and its application to the pushforward
of the actual original binary Proj's rational function sheaf. This is not acyclicity of
normalization structure sheaf. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

set_option backward.isDefEq.respectTransparency false in
theorem originalTopCatFlasque_H1_subsingleton {X : TopCat.{u}}
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) [TopCat.Sheaf.IsFlasque F] :
    Subsingleton (F.H 1) := by
  let f := Injective.ι F
  let S := ShortComplex.cokernelSequence f
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
      (inferInstanceAs (Mono (Injective.ι F))) (inferInstanceAs (Epi (cokernel.π f)))
  let _ : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
  let _ : TopCat.Sheaf.IsFlasque S.X₁ := inferInstanceAs (TopCat.Sheaf.IsFlasque F)
  let hT : IsTerminal (⊤ : Opens X) := isTerminalTop
  let e₂ := Sheaf.H.equiv₀ S.X₂ hT
  let e₃ := Sheaf.H.equiv₀ S.X₃ hT
  have he : Epi (S.g.hom.app (op (⊤ : Opens X))) :=
    TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have hzero : Sheaf.H.map S.f 1 a = 0 :=
    Abelian.Ext.eq_zero_of_injective (n := 0) (Sheaf.H.map S.f 1 a)
  obtain ⟨b, hb⟩ := Sheaf.H.longSequence_exact₁ hS a hzero (rfl : 0 + 1 = 1)
  obtain ⟨c, hc⟩ := (AddCommGrpCat.epi_iff_surjective _).mp he (e₃ b)
  have hc' : Sheaf.H.map S.g 0 (e₂.symm c) = b :=
    (Sheaf.H.equiv₀_symm_naturality hT S.g c).trans
      ((congrArg e₃.symm hc).trans (e₃.symm_apply_apply b))
  have hcomp :
      AddCommGrpCat.ofHom (Sheaf.H.map S.g 0) ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ hS 0 1 rfl) = 0 :=
    (Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1
  have hc0 : Sheaf.H.δ hS 0 1 rfl (Sheaf.H.map S.g 0 (e₂.symm c)) = 0 :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hcomp) (e₂.symm c)
  exact hb.symm.trans ((congrArg (Sheaf.H.δ hS 0 1 rfl) hc').symm.trans hc0)

variable (K : Type u) [Field K]

def originalNormalizationRationalPushforward :
    TopCat.Sheaf AddCommGrpCat.{u} (LiteralSexticQuotientProj K) := by
  classical
  exact (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (literalSexticOriginalToQuotient K).base).obj
    (skyscraperSheaf (genericPoint (Proj (grade K)))
      (AddCommGrpCat.of (Proj (grade K)).functionField))

theorem originalNormalizationRationalPushforward_isFlasque :
    TopCat.Sheaf.IsFlasque (originalNormalizationRationalPushforward K) := by
  classical
  let F := skyscraperSheaf (genericPoint (Proj (grade K)))
    (AddCommGrpCat.of (Proj (grade K)).functionField)
  let _ : TopCat.Sheaf.IsFlasque F :=
    isFlasque_skyscraperSheaf_of_hasZeroObject
      (genericPoint (Proj (grade K))) (AddCommGrpCat.of (Proj (grade K)).functionField)
  exact TopCat.Sheaf.IsFlasque.pushforward_isFlasque F (literalSexticOriginalToQuotient K).base

theorem originalNormalizationRationalPushforward_H1_subsingleton :
    Subsingleton ((originalNormalizationRationalPushforward K).H 1) := by
  let _ : TopCat.Sheaf.IsFlasque (originalNormalizationRationalPushforward K) :=
    originalNormalizationRationalPushforward_isFlasque K
  exact originalTopCatFlasque_H1_subsingleton (originalNormalizationRationalPushforward K)

end EPIPaperISexticProj
