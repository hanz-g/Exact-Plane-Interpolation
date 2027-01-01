import EPIPaperIBridgeComparisonCommonComparison
import EPIPaperIBridgeComparisonTraceOfParameter

/-! The old and slow comparison maps are related by the trace of the other bridge -/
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
variable {A : Y.Modules} (F : (pb p).obj M ⟶ A)
variable {k : S ⟶ X} {i : Z ⟶ S} {l : S ⟶ Y}
    {d : B ⟶ S} (g : k = l ≫ p)
    {σ : Z ⟶ Y}
open CategoryTheory.Limits MonoidalCategory
variable (J : X.IdealSheafData)
    (U : (J.comap k).sheaf ≅ (pb k).obj N)
variable [IsClosedImmersion k]
    (h : k.ker ≤ J) (a : 𝟙_ X.Modules ≅ k.ker.sheaf)
    (e : i ≫ k = s ≫ p) (e' : i ≫ k = σ ≫ p)
open Functor.LaxMonoidal
open BinaryFrame
variable {T : Z.Modules} {O : Y.IdealSheafData} (χ : T ≅ (pb σ).obj O.sheaf)

include g e e' h a U in
theorem two_bridges (c : (J.comap p).IsEffectiveCartier)
    (d : (J.comap k).IsEffectiveCartier)
    (time : k.ker.IsEffectiveCartier)
    (total : (k.ker.comap p).IsEffectiveCartier)
    (prod : k.ker.comap p = J.comap p * O) :
    ∃ (n : (pb l).obj ((pb p).obj N) ≅ (pb l).obj (J.comap p).sheaf)
      (f : (pb s).obj ((pb p).obj N) ⊗ T ⟶ (pb s).obj (J.comap p).sheaf),
      ∀ {B : Scheme.{u}} {w : B ⟶ Y} {t : B ⟶ Z} {d : B ⟶ S}
        (c : w = t ≫ s) (j : w = d ≫ l), d = t ≫ i →
        μ (pb t) _ T ≫ (pb t).map f = evaluate (across c j n).hom
          ((pb t).map (χ.hom ≫ asCut σ O) ≫ (pullbackObjUnitIso t).hom) := by
  obtain ⟨n,hn⟩ := common_slope g J U c d
  obtain ⟨a',ha⟩ := time_trace e' J a h time total prod
  obtain ⟨f,hf⟩ := simultaneous g J U h a e e'
    (tensorIso (Iso.refl _) χ ≪≫ a') n hn
  refine ⟨n,f,?_⟩
  intro B w t d c j hd
  rw [hf c j hd,exchange,ha]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
