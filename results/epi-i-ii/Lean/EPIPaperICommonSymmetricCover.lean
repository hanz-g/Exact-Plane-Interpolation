import EPIPaperICommonSymmetricCofinal

/-! Every exact extension with distinguished unit and invertible quotient admits the adapted affine basis, also trivializing the twist. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

structure Chart (j : 𝟙_ X.Modules ⟶ V) (q : V ⟶ W) (T : X.Modules) where
  domain : X.Opens
  affine : IsAffineOpen domain
  pair : Pair V domain
  good : Adapted j q (unitFrame domain) pair
  twist : LineFrame T domain

theorem cover (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X) :
    Opens.IsBasis (Set.range (Chart.domain (j:=j) (q:=q) (T:=L.obj))) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hx => ?_
  obtain ⟨C,hc,⟨l⟩⟩ := line_around L x
  obtain ⟨O,k,h,d,⟨w⟩⟩ := line_affine M (show x ∈ C ⊓ U from ⟨hc,hx⟩)
  obtain ⟨b,t⟩ := adapted_exists a k (unitFrame O) w
  exact ⟨O,⟨⟨O,k,b,t,l.restrict (homOfLE (d.trans inf_le_left))⟩,rfl⟩,h,d.trans inf_le_right⟩

theorem row_qc (a : (ShortComplex.mk j q z).ShortExact) :
    V.IsQuasicoherent :=
  (isQuasicoherent X).prop_X₂_of_shortExact a inferInstance inferInstance

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
