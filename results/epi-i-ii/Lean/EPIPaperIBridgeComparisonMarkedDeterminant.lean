import EPIPaperIBridgeComparisonOldSlope

/-! The alternating expression descends to the marked line on the slow bridge -/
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

theorem marked_cross :
    ∃ d' : (pb s).obj ((pb p).obj N) ⟶ (pb s).obj (J.comap p).sheaf ⊗ (pb σ).obj (J.comap p).sheaf,
      through e u₀ G₀ ≫ d' = cross X₀ (leg e F₀) (leg e' F₀) := by
  obtain ⟨d,hd⟩ := old_cross J k i h a (leg e F₀) (leg e' F₀)
  exact ⟨_,(transport_cross e u₀ J U d).trans hd⟩

theorem marked_zero : X₀ ≫ through e u₀ G₀ = 0 := by
  apply through_zero
  rw [← Category.assoc,old_value,zero_comp]

omit [IsClosedImmersion k] in
theorem marked_epi : Epi (through e u₀ G₀) := by
  apply through_epi

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
