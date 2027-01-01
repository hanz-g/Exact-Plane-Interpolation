import BiranIIProjStructureRead
import BiranIINonemptyIntegralProj

namespace BiranII
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
universe u

theorem actualOpen_appTop_injective {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] [Nonempty X] [IsIntegral Y] : Function.Injective g.appTop := by
  classical
  let W : Y.Opens := g ''ᵁ (g ⁻¹ᵁ ⊤)
  have : Nonempty W := by
    let x : X := Classical.choice inferInstance
    exact ⟨⟨g x, ⟨x, Set.mem_univ _, rfl⟩⟩⟩
  intro s t eq
  apply map_injective_of_isIntegral Y (homOfLE (le_top : W ≤ ⊤))
  have hh := congrArg (fun u : Γ(Y, ⊤) ⟶ Γ(Y, W) => u s = u t) (g.app_appIso_inv ⊤)
  exact hh.mp (congrArg (g.appIso (g ⁻¹ᵁ ⊤)).inv eq)

variable {C : Type u} {σ : Type*} [CommRing C] [IsDomain C] [SetLike σ C] [AddSubgroupClass σ C]
    (G : ℕ → σ) [GradedRing G] (f : C) {m : ℕ} (hf : f ∈ G m) (hm : 0 < m)

theorem actualProjStructureRead_injective [Nontrivial (Away G f)] :
    Function.Injective (projChartStructureRead G f hf hm) := by
  let j := Proj.awayι G f hf hm
  have : Nonempty (Proj G) := Nonempty.map j inferInstance
  have : IsIntegral (Proj G) := nonempty_integral_proj G
  exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective.comp (actualOpen_appTop_injective j)

end
end BiranII
