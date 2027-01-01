import EPIPaperIBridgeComparisonMarkedDeterminant

/-! One comparison morphism works simultaneously in every contact fiber -/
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
local notation "G₀" => (J.pullbackSheafHom k ≫ U.hom)
local notation "F₀" => (J.pullbackSheafHom p)
variable [IsClosedImmersion k]
    (h : k.ker ≤ J) (a : 𝟙_ X.Modules ≅ k.ker.sheaf)
    (e : i ≫ k = s ≫ p) (e' : i ≫ k = σ ≫ p)
local notation "ξ" => (a.hom ≫ Scheme.IdealSheafData.sheafHomOfLE k.ker h)
local notation "u₀" => (rfl : i ≫ k = i ≫ k)
local notation "X₀" => (take (i ≫ k) ξ)
open Functor.LaxMonoidal
variable {T : Z.Modules} (m : (pb σ).obj (J.comap p).sheaf ⊗ T ≅ 𝟙_ Z.Modules)
    (n : (pb l).obj ((pb p).obj N) ≅ (pb l).obj (J.comap p).sheaf)

include e in
theorem simultaneous (slope : leg g F₀ = G₀ ≫ (via g N).hom ≫ n.hom) :
    ∃ f : (pb s).obj ((pb p).obj N) ⊗ T ⟶ (pb s).obj (J.comap p).sheaf,
      ∀ {B : Scheme.{u}} {w : B ⟶ Y} {t : B ⟶ Z} {d : B ⟶ S}
        (c : w = t ≫ s) (j : w = d ≫ l), d = t ≫ i →
        μ (pb t) _ T ≫ (pb t).map f = evaluate (across c j n).hom
          ((pb t).map (contraction (X₀ ≫ leg e' F₀) m) ≫ (pullbackObjUnitIso t).hom) := by
  obtain ⟨a',ha⟩ := marked_cross J U h a e e'
  have := marked_epi J U e
  refine ⟨join m a',?_⟩
  intro B w t d c j hd
  exact node_of_cross (s := t) m (leg e F₀) (through e u₀ G₀) X₀ (leg e' F₀)
    (marked_zero J U h a e) a' ha (across c j n)
    (leg_match e F₀ g u₀ G₀ n c j slope hd)

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
