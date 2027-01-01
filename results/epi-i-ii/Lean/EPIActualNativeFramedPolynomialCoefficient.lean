import EPIActualNativeHomScalar
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Evaluating a true rank-one Hom in its two actual frames gives a
linear coefficient map over the actual scheme scalar. Composing with
a compatible ring of chart coordinates does not change the evaluation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFramedPolynomialCoefficient
universe u
variable {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private def unitCoefficient (X : Scheme.{u}) : (O X ⟶ O X) ≃+ Γ(X,⊤) where
  toEquiv := (O X).unitHomEquivTop
  map_add' _ _ := rfl

/-- Send an actual native morphism to its coefficient in the two
given structure-module frames and then to a compatible affine ring. -/
def actualFramedCoordinateLinear {A B : X.Modules}
    (c : R →+* Γ(X,⊤)) (b : Γ(X,⊤) →+* S) (hb : b.comp c = algebraMap R S)
    (eA : O X ≅ A) (eB : O X ≅ B) :
    letI := actualNativeHomModule c A B
    (A ⟶ B) →ₗ[R] S := by
  let _ := actualNativeHomModule c A B
  let k := eA.symm.homCongr eB.symm
  let v := unitCoefficient X
  refine { toFun := fun m => b (v (k m)), map_add' := ?_, map_smul' := ?_ }
  · intro m n
    have h : k (m+n) = k m + k n := by
      change eA.hom ≫ (m+n) ≫ eB.inv = (eA.hom ≫ m ≫ eB.inv) + (eA.hom ≫ n ≫ eB.inv)
      rw [Preadditive.add_comp, Preadditive.comp_add]
    rw [h, v.map_add, map_add]
  · intro r m
    let s := c r
    have h : k (r • m) = (k m) ≫ (O X).globalSectionsSmul s := by
      change eA.hom ≫ (m ≫ B.globalSectionsSmul s) ≫ eB.inv =
        (eA.hom ≫ m ≫ eB.inv) ≫ (O X).globalSectionsSmul s
      simp only [Category.assoc]
      rw [globalSectionsSmul_naturality eB.inv s]
    have hv : v (k (r • m)) = s * v (k m) :=
      (congrArg v h).trans ((unitHomEquivTop_comp (O X) (k m) ((O X).globalSectionsSmul s)).trans
        (globalSectionsSmul_app_top_apply (O X) s (v (k m))))
    change b (v (k (r • m))) = r • b (v (k m))
    rw [hv, map_mul, Algebra.smul_def]
    exact congrArg (fun r : S => r * b (v (k m))) (RingHom.congr_fun hb r)

theorem actualFramedCoordinateLinear_apply {A B : X.Modules}
    (c : R →+* Γ(X,⊤)) (b : Γ(X,⊤) →+* S) (hb : b.comp c = algebraMap R S)
    (eA : O X ≅ A) (eB : O X ≅ B) (m : A ⟶ B) :
    actualFramedCoordinateLinear c b hb eA eB m =
      b ((O X).unitHomEquivTop (eA.hom ≫ m ≫ eB.inv)) := rfl

theorem actualFramedCoordinateLinear_injective {A B : X.Modules}
    (c : R →+* Γ(X,⊤)) (b : Γ(X,⊤) →+* S) (hb : b.comp c = algebraMap R S)
    (eA : O X ≅ A) (eB : O X ≅ B) (hi : Function.Injective b) :
    Function.Injective (actualFramedCoordinateLinear c b hb eA eB) :=
  hi.comp ((unitCoefficient X).injective.comp (eA.symm.homCongr eB.symm).injective)

end EPI.ActualNativeFramedPolynomialCoefficient
