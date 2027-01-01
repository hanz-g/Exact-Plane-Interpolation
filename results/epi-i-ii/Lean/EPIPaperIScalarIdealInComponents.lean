import EPIPaperIScalarAlongByTest

/-! A common line presents the restrictions of Cartier ideals. Away from their cuts its ambient unit frame pulls back to the section with value one. -/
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
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}

open EPI.Elliptic.MarkedCubic
variable {T : Y.Modules} {S S' : Y.Opens}
    {u : T ⟶ 𝟙_ Y.Modules} {v : T ⟶ 𝟙_ Y.Modules}
    {L : LineFrame T S}
variable (l : (pullback q).obj M ≅ T) (d : (pullback q).obj N ≅ T)
    {x y : K}
variable {I I' : X.IdealSheafData}

def asCut (q : Y ⟶ X) (I : X.IdealSheafData) :
    (pullback q).obj I.sheaf ⟶ 𝟙_ Y.Modules :=
  I.pullbackSheafHom q ≫ (I.comap q).sheafι

theorem cut_section (s : Γ(I.sheaf,U)) :
    (asCut q I).app (q ⁻¹ᵁ U) (q.pullbackSections I.sheaf U s) =
      (q.app U (I.sheafι.app U s) : Γ(Y,q ⁻¹ᵁ U)) := by
  change (I.comap q).sheafι.app _ ((I.pullbackSheafHom q).app _ _) = _
  rw [show q.pullbackSections I.sheaf U s =
    ((pullbackPushforwardAdjunction q).unit.app I.sheaf).app U s from rfl,
    pullbackSheafHom_app_unit_app,sheafι_app_sectionMk]

theorem cut_one (l : (pullback q).obj I.sheaf ≅ T)
    (c : l.hom ≫ u = asCut q I) (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U))
    (e : U ≤ I.support.compl) :
    observed p h u (((outside_ideal e).onPreimage q).via l).section₀ = 1 := by
  change evalTrait p h ((l.hom ≫ u).app _ (q.pullbackSections _ _ (outside_ideal e).section₀)) = 1
  rw [c,cut_section]
  exact (map_one ((evalTrait p h).comp (q.app U).hom))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
