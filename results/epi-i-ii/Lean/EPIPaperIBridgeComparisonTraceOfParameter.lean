import EPIPaperIBridgeComparisonPullPairing
import EPIPaperIScalarPresentCut

/-! The same parameter evaluated on a bridge cuts the actual old trace -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y Z S C B : Scheme.{u}} {p : Y ⟶ X} {s : Z ⟶ Y} {b : Z ⟶ X}
    {v : B ⟶ X} {w : B ⟶ Y} {t : B ⟶ Z} {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback
variable {A : Y.Modules} (e : b = s ≫ p) (F : (pb p).obj M ⟶ A)
open MonoidalCategory
variable (J : X.IdealSheafData)
variable {O I : Y.IdealSheafData} (t₀ : 𝟙_ Y.Modules ⟶ I.sheaf)
variable {D : X.IdealSheafData} (a : 𝟙_ X.Modules ≅ D.sheaf) (h : D ≤ J)
open BinaryFrame
local notation "ξ" => (a.hom ≫ Scheme.IdealSheafData.sheafHomOfLE D h)

include e in
theorem time_trace (d : D.IsEffectiveCartier)
    (m : (D.comap p).IsEffectiveCartier) (w : D.comap p = J.comap p * O) :
    ∃ f : ((pb s).obj (J.comap p).sheaf ⊗ (pb s).obj O.sheaf) ≅ 𝟙_ Z.Modules,
      contraction (take b ξ ≫ leg e (J.pullbackSheafHom p)) f = asCut s O := by
  obtain ⟨f,hf⟩ := time_product J a h p d m w
  have t : contraction (timeMap J a h p) f = includeI O := by
    rw [contraction,hf,Iso.inv_hom_id_assoc]
  refine ⟨pullPair f s,?_⟩
  rw [take_leg]
  exact (pull_contraction (timeMap J a h p) f s).trans
    ((congrArg (fun u => (pb s).map u ≫ (pullbackObjUnitIso s).hom) t).trans
      (projected s O).symm)

theorem exchange {A U V : Z.Modules} (x : 𝟙_ Z.Modules ⟶ A)
    (f : A ⊗ U ≅ 𝟙_ Z.Modules) (l : V ≅ U) :
    contraction x (MonoidalCategory.tensorIso (Iso.refl A) l ≪≫ f) =
      l.hom ≫ contraction x f := by
  rw [contraction,contraction,Iso.trans_hom,tensorIso_hom,Iso.refl_hom,
    id_tensorHom,← Category.assoc (x ▷ V),← whisker_exchange,Category.assoc,
    leftUnitor_inv_naturality_assoc]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
