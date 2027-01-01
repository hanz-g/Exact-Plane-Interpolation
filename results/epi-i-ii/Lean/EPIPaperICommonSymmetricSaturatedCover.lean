import EPIPaperICommonSymmetricIntegral
import EPIPaperICommonSymmetricKernel
import EPIPaperICommonLiftTensorFrame

/-! Adapted affines for the saturated line through the moving zero -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]


structure SaturatedChart (j : D.obj ⟶ V) (q : V ⟶ W) (T : X.Modules) where
  domain : X.Opens
  affine : IsAffineOpen domain
  pair : Pair V domain
  line : LineFrame D.obj domain
  good : Adapted j q line pair
  twist : LineFrame T domain

omit [V.IsQuasicoherent] in
theorem saturated_cover (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X) :
    Opens.IsBasis (Set.range (SaturatedChart.domain (j:=j) (q:=q) (T:=L.obj))) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hx => ?_
  obtain ⟨C,hc,⟨l⟩⟩ := line_around L x
  obtain ⟨G,hg,⟨e⟩⟩ := line_around D x
  obtain ⟨O,k,h,d,⟨w⟩⟩ := line_affine M (show x ∈ G ⊓ C ⊓ U from ⟨⟨hg,hc⟩,hx⟩)
  let r := e.restrict (homOfLE (d.trans (inf_le_left.trans inf_le_left)))
  obtain ⟨b,t⟩ := adapted_exists a k r w
  exact ⟨O,⟨⟨O,k,b,r,t,l.restrict (homOfLE (d.trans (inf_le_left.trans inf_le_right)))⟩,rfl⟩,
    h,d.trans inf_le_right⟩

theorem saturated_detects [IsIntegral X] (a : (ShortComplex.mk j q z).ShortExact)
    (L : InvertibleSheaf X) (m : ℕ) : Detects (symPow V m ⊗ L.obj) := by
  apply detects_basis _ (saturated_cover a L)
  intro i k f n
  have : Nonempty k.domain := n
  exact detects_chart f i.affine k.affine i.good k.good i.twist k.twist m

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
