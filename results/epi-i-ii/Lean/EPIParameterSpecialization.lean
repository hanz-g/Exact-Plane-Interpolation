import EPIObstructionLinear

/-! A parameter of a multi-directional first-order base acts on a
one-dimensional slice by its specified tangent coefficient. Recover
the effect on the kernel by cancelling the injection of the slice
row. This uses no choice of splittings. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
  {A B : X.Modules} {M : Y.Modules} {L : Z.Modules}
  (D : ExtRow A B) (E : ExtRow M M) (φ : D.sc.map (pullback f) ⟶ E.sc)
  (r : (pullback g).obj M ⟶ L)

theorem on_parameter (d : D.E ⟶ A) {s : Γ(X,⊤)} {ε c : Γ(Y,⊤)}
    (hd : d ≫ D.i = globalSectionsSmul D.E s)
    (he : globalSectionsSmul E.E ε = E.p ≫ E.i)
    (hs : f.appTop s = c * ε) :
    (pullback f).map d ≫ φ.τ₁ = φ.τ₂ ≫ E.p ≫ globalSectionsSmul M c := by
  have e : φ.τ₁ ≫ E.i = (pullback f).map D.i ≫ φ.τ₂ := φ.comm₁₂
  apply (cancel_mono E.i).mp
  rw [Category.assoc,e,← Category.assoc,← Functor.map_comp,hd,
      pullback_map_globalSectionsSmul,hs,globalSectionsSmul_naturality,
      globalSectionsSmul_mul,he]
  rw [Category.assoc,Category.assoc,Category.assoc,globalSectionsSmul_naturality]

abbrev alongTower (u : (pullback f).obj A ⟶ M) :=
  (pullbackComp g f).inv.app A ≫ (pullback g).map u ≫ r

theorem read_parameter (d : D.E ⟶ A) {s : Γ(X,⊤)} {ε c : Γ(Y,⊤)}
    (hd : d ≫ D.i = globalSectionsSmul D.E s)
    (he : globalSectionsSmul E.E ε = E.p ≫ E.i)
    (hs : f.appTop s = c * ε) :
    (pullback (g ≫ f)).map d ≫ alongTower f g r φ.τ₁ =
      alongTower f g r (φ.τ₂ ≫ E.p) ≫ globalSectionsSmul L (g.appTop c) := by
  have a : (pullback (g ≫ f)).map d ≫ (pullbackComp g f).inv.app A =
      (pullbackComp g f).inv.app D.E ≫ (pullback g).map ((pullback f).map d) :=
    (pullbackComp g f).inv.naturality d
  unfold alongTower
  rw [← Category.assoc,a,Category.assoc,← Functor.map_comp_assoc,
    on_parameter f D E φ d hd he hs,← Category.assoc φ.τ₂ E.p,
    Functor.map_comp,pullback_map_globalSectionsSmul,Category.assoc,globalSectionsSmul_naturality]
  simp only [Category.assoc]

end
end EPI.ExtRow
