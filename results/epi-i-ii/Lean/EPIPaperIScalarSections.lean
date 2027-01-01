import EPIPaperIScalarBasisGluing

/-! The elementary projections give actual global sections of all n+1 scalar line bundles. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar (pair pair_change pair_smul pair_add map_pair)
variable {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
variable {C A : Chart j q L.obj}


open TopologicalSpace

abbrev Framed (j : 𝟙_ X.Modules ⟶ V) (q : V ⟶ W) (T D : X.Modules) :=
  Σ A : Chart j q T, LineFrame D A.domain

theorem framed_cover (h : (ShortComplex.mk j q z).ShortExact) (L P : InvertibleSheaf X) :
    Opens.IsBasis (Set.range (fun r : Framed j q L.obj P.obj => r.1.domain)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  obtain ⟨O,ho,⟨p⟩⟩ := line_around P x
  obtain ⟨_,⟨C,rfl⟩,a,b⟩ := Opens.isBasis_iff_nbhd.mp (cover h L) (show x ∈ O ⊓ U from ⟨ho,hx⟩)
  exact ⟨C.domain,⟨⟨C,p.restrict (homOfLE (b.trans inf_le_left))⟩,rfl⟩,a,b.trans inf_le_right⟩

variable [V.IsQuasicoherent]

theorem scalar_exists (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj) (s : Γ(symPow V m ⊗ L.obj,⊤)) (i : Fin (m+1)) :
    ∃! x : Γ((scalarLine P M L m i.val).obj,⊤),
      ∀ r : Framed j q L.obj P.obj,
        (scalarLine P M L m i.val).obj.presheaf.map r.1.domain.leTop.op x =
          r.1.scalarPiece r.2 g s i :=
  basis_glue _ (framed_cover h L P) _ _ (fun A B f =>
    Chart.piece_restrict z f B.2 A.2 g s i)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
