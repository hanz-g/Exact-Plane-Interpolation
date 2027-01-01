import EPIPaperICommonGermBranchUniformizer

/-! A single affine frame for all orders, containing the marked point and a chosen uniformizer. -/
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

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
   {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra

open IsLocalRing Scheme.IdealSheafData
variable {Y : Scheme.{u}} {J : Y.IdealSheafData}


theorem uniform_chart [IsSeparated (X ↘ Spec (.of K))]
    (a₀ : (ShortComplex.mk j π z).ShortExact) (L : InvertibleSheaf X)
    (g : X ⟶ Y) (c : J.IsEffectiveCartier) (P : Branch.RationalSection K (J.comap g))
    (t : Branch.AtTrace (K:=K) (J.comap g) K) (k : t.HasParameter) :
    ∃ (B : Chart j π L.obj) (h : t.g (closedPoint (PowerSeries K)) ∈ B.domain),
      Parameter (L:=L) t B h := by
  obtain ⟨W,h₀,x,kx⟩ := k
  let z₀ := t.g (closedPoint (PowerSeries K))
  obtain ⟨U,h,y,_,e⟩ := c (g z₀)
  have s : z₀ ∈ W ⊓ g ⁻¹ᵁ U.val := ⟨h₀,h⟩
  obtain ⟨_,⟨B,rfl⟩,v,d⟩ := Opens.isBasis_iff_nbhd.mp (cover a₀ L) s
  have p := t.support P (U:=B.domain) v
  have a := d.trans inf_le_right
  refine ⟨B,v,p,?_,X.presheaf.map (homOfLE (d.trans inf_le_left)).op x,
    (t.shrink v (d.trans inf_le_left) h₀ x).trans kx⟩
  refine ⟨P.residue p,(g.appLE U B.domain a).hom y,P.kernel p B.affine,?_⟩
  rw [ideal_comap_of_le J g U ⟨B.domain,B.affine⟩ a,e,Ideal.map_span,Set.image_singleton]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
