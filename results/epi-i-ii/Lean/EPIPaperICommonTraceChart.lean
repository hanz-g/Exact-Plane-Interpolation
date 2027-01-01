import EPIPaperICommonGermPointRestriction

/-! A chart on the actual curve with a principal equation for a single transverse rational intersection. -/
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
  [V.IsQuasicoherent] {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra


open Module EPI.Elliptic Scheme.IdealSheafData
variable {Y : Scheme.{u}} {J : Y.IdealSheafData}

omit [V.IsQuasicoherent] in
theorem supported_chart [IsSeparated (X ↘ Spec (.of K))]
    (a₀ : (ShortComplex.mk j π z).ShortExact) (L : InvertibleSheaf X)
    (g : X ⟶ Y) (c : J.IsEffectiveCartier) (P : Branch.RationalSection K (J.comap g)) :
    ∃ B : Chart j π L.obj, ((J.comap g).support : Set X) ⊆ B.domain ∧
      SimpleIdeal K ((J.comap g).ideal ⟨B.domain,B.affine⟩) := by
  let x := P.x (default : PrimeSpectrum K)
  obtain ⟨U,h,y,_,e⟩ := c (g x)
  have s : x ∈ g ⁻¹ᵁ U.val := h
  obtain ⟨_,⟨B,rfl⟩,v,d⟩ := Opens.isBasis_iff_nbhd.mp (cover a₀ L) s
  have p := P.contains (w:=(default : PrimeSpectrum K)) (U:=B.domain) v
  refine ⟨B,p,P.residue p,(g.appLE U B.domain d).hom y,P.kernel p B.affine,?_⟩
  rw [ideal_comap_of_le J g U ⟨B.domain,B.affine⟩ d,e,Ideal.map_span,Set.image_singleton]

theorem trace_cost [IsProper (X ↘ Spec (.of K))]
    (a₀ : (ShortComplex.mk j π z).ShortExact) (L : InvertibleSheaf X)
    (g : X ⟶ Y) (c : J.IsEffectiveCartier) (P : Branch.RationalSection K (J.comap g))
    (d : Monotone u₀) (m : ℕ) :
    finrank K Γ(symPow V m ⊗ L.obj,⊤) ≤ finrank K (sections K j π (J.comap g) u₀ m L.obj) +
      ∑ i : Fin (m+1), u₀ i := by
  obtain ⟨B,p,u⟩ := supported_chart a₀ L g c P
  exact chart_cost K a₀ B p u d m

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
