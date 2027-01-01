import EPIPaperICommonSymmetricFrameIso

/-! Changes in ambient equations restrict along the actual morphism. Their scalar coefficients are restricted by the same map. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
open BinaryFrame EPI.ExtRow
variable {X Y : Scheme.{u}} {U : X.Opens} {O : Y.Opens} {A B : X.Modules}
  (D : ExtRow A A) (b : B ⟶ A) (g : Y ⟶ X) (h : O ≤ g ⁻¹ᵁ U)



theorem pull_one :
    (pullbackObjUnitIso g).hom.app O
      (g.pullbackSectionsLE (𝟙_ X.Modules) U O h (1 : Γ(X,U))) = (1 : Γ(Y,O)) := by
  refine (Hom.naturality_apply (pullbackObjUnitIso g).hom (homOfLE h)
    (g.pullbackSections (𝟙_ X.Modules) U (1 : Γ(X,U)))).trans ?_
  have r := g.pullbackObjUnitIso_hom_app_pullbackSections U (1 : Γ(X,U))
  exact (congrArg ((𝟙_ Y.Modules).presheaf.map (homOfLE h).op) r).trans
    (by change Y.presheaf.map (homOfLE h).op (g.app U 1) = 1
        rw [map_one,map_one])

theorem pulled_change {ε : Γ(X,⊤)} (p : globalSectionsSmul D.E ε = D.p ≫ D.i)
    {s t : Γ((D.along b).E,U)} (n : Γ(D.E,U)) (z : Γ(X,U))
    (l : (first D b).app U s = (first D b).app U t + X.presheaf.map U.leTop.op ε • z • n)
    (k : (D.along b).p.app U s = (D.along b).p.app U t) :
    g.pullbackSectionsLE (D.along b).E U O h s =
      g.pullbackSectionsLE (D.along b).E U O h t + g.appLE U O h z •
        ((pullback g).map (D.along b).i).app O
          (g.pullbackSectionsLE A U O h (D.p.app U n)) := by
  rw [of_parameter D b p n z l k,_root_.map_add,LinearMap.map_smulₛₗ,
    Scheme.Hom.pullbackSectionsLE_naturality]

end
end EPI.Incidence.Coble.TwoWeights.Lift
