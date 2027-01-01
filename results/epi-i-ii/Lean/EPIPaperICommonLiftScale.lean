import EPIPaperICommonLiftOverlap

/-! Rescaling the ambient generator and changing the lift contribute the two entries of the triangular transition, with no inversion. -/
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


variable {ε : Γ(X,⊤)} (p : globalSectionsSmul D.E ε = D.p ≫ D.i)
  (hg : g.appTop ε = 0) (L : InvertibleSheaf Y)
  (r : (pullback g).obj A ≅ L.obj.dual)

variable (T : Thickening ε B) (R : Rows L)

variable {D b g L r T R} (Q : Square D b g L r T R)
variable {P : Y.Opens} {W : X.Opens}



theorem generator_scale (n m : LineFrame D.E U) (c : Γ(X,U))
    (k : m.section₀ = c • n.section₀) :
    (generator D g h p hg L r m).section₀ =
      g.appLE U O h c • (generator D g h p hg L r n).section₀ := by
  let F : Γ((pullback g).obj D.E,O) →ₗ[Γ(Y,O)] Γ(L.dual.obj,O) :=
    ((sectionsFunctor O).map (baseIso D g p hg ≪≫ toDual g L r).hom).hom
  change F (g.pullbackSectionsLE D.E U O h m.section₀) =
    (show Γ(Y,O) from g.appLE U O h c) • F (g.pullbackSectionsLE D.E U O h n.section₀)
  rw [k,LinearMap.map_smulₛₗ,_root_.map_smul]

theorem compare_tensors {V H : Y.Modules} (e f : LineFrame H O)
    (x y w : Γ(V,O)) (c z : Γ(Y,O))
    (d : f.section₀ = c • e.section₀)
    (a : twistFrame V e x = twistFrame V f y + z • twistFrame V e w) :
    x = c • y + z • w := by
  apply (twistFrame V e).injective
  rw [a,_root_.map_add,_root_.map_smul,_root_.map_smul]
  apply congrArg (· + z • twistFrame V e w)
  change tmulRight V (L:=H) (U:=O) f.section₀ y =
    c • tmulRight V (L:=H) (U:=O) e.section₀ y
  rw [d,tmulRight_smul]

end
end EPI.Incidence.Coble.TwoWeights.Lift
