import EPIPaperIScalarSameComponentValue

/-! The monoidal isomorphism for actual pullback sends the product of generators to the product of their pullbacks. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
variable {j : (pullback q).obj F ≅ (pullback q).obj G}
    {f' : LineFrame F U} {g' : LineFrame G U} {s : K}



theorem tensor_sections (v : M ⟶ N) (w : F ⟶ G)
    (a : Γ(M,U)) (b : Γ(F,U)) :
    (v ⊗ₘ w).app U (tmulRight M b a) =
      tmulRight N (w.app U b) (v.app U a) := by
  rw [tensorHom_def]
  exact (congrArg ((N ◁ w).app U) (whiskerRight_app_tmulRight M v b a)).trans
    (whiskerLeft_app_tmulRight N w b _)

theorem split_tensor (q : Y ⟶ X) (f : LineFrame M U) (f' : LineFrame F U) :
    (Functor.Monoidal.μIso (pullback q) M F).inv.app _
        (q.pullbackSections (M ⊗ F) U (together f f').section₀) =
      tmulRight ((pullback q).obj M) (q.pullbackSections F U f'.section₀)
        (q.pullbackSections M U f.section₀) := by
  exact q.δ_app_pullbackSections_μ M U F f.section₀ f'.section₀

def tensor_comparison (i : (pullback q).obj M ≅ (pullback q).obj N)
    (j : (pullback q).obj F ≅ (pullback q).obj G) :
    (pullback q).obj (M ⊗ F) ≅ (pullback q).obj (N ⊗ G) :=
  (Functor.Monoidal.μIso (pullback q) M F).symm ≪≫
    (i ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso (pullback q) N G

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
