import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import EPIPaperICommonGermStrictTransform

/-! Reading on a disk with the right scheme-theoretic image loses no section of a reduced curve. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}


variable {X Z : Scheme.{u}} {J : X.IdealSheafData}

theorem dense (g : Z ⟶ J.subscheme) [QuasiCompact (g ≫ J.subschemeι)]
    (e : (g ≫ J.subschemeι).ker = J) : IsDominant g := by
  rw [isDominant_iff,DenseRange,dense_iff_closure_eq,
    (IsClosedImmersion.isClosedEmbedding J.subschemeι).isEmbedding.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  change J.subschemeι ⁻¹' closure (Set.range (g ≫ J.subschemeι)) = _
  rw [← Scheme.Hom.support_ker,e,← range_subschemeι]
  exact Set.preimage_range _

theorem reads_all (l : Z ⟶ X) [QuasiCompact l] (e : l.ker = J) [IsReduced J.subscheme] :
    ∃ g : Z ⟶ J.subscheme, g ≫ J.subschemeι = l ∧ IsSchemeTheoreticallyDominant g := by
  have k : J.subschemeι.ker ≤ l.ker := by rw [ker_subschemeι,e]
  let g := IsClosedImmersion.lift _ l k
  have t : g ≫ J.subschemeι = l := IsClosedImmersion.lift_fac _ _ _
  have : QuasiCompact (g ≫ J.subschemeι) := by rw [t]; infer_instance
  have := dense g (by rw [t,e])
  exact ⟨g,t,IsSchemeTheoreticallyDominant.of_isDominant g⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
