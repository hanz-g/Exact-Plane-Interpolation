import EPIPaperICommonSymmetricPatch
import EPIPaperICommonLiftScale

/-! Local data for the first order family. The single equation on the ambient open is required to reduce to the prescribed central equation. -/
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



structure Local where
  ambient : X.Opens
  region : Y.Opens
  affine : IsAffineOpen region
  inside : region ≤ g ⁻¹ᵁ ambient
  frame : LineFrame D.E ambient
  equation : Γ(D.E,ambient)
  reduces : D.p.app ambient equation = b.app ambient (T.p.app ambient (1 : Γ(X,ambient)))

variable {D b g L r T R}
variable (C : Local D b g T)

def Local.pair : Γ((D.along b).E,C.ambient) :=
  (components D b _ _ C.reduces).choose

theorem Local.first_pair : (first D b).app C.ambient C.pair = C.equation :=
  (components D b _ _ C.reduces).choose_spec.1

theorem Local.second_pair :
    (D.along b).p.app C.ambient C.pair = T.p.app C.ambient (1 : Γ(X,C.ambient)) :=
  (components D b _ _ C.reduces).choose_spec.2

variable (Q : Square D b g L r T R)
variable {H : Y.Modules}

def Local.chart (w : LineFrame H C.region) : BinaryFrame.Chart R.i R.p H where
  domain := C.region
  affine := C.affine
  pair := (Q.adapted C.inside hg C.affine
    (generator D g C.inside p hg L r C.frame) C.pair C.second_pair).choose
  good := (Q.adapted C.inside hg C.affine
    (generator D g C.inside p hg L r C.frame) C.pair C.second_pair).choose_spec.1
  twist := w

theorem Local.chart_top (w : LineFrame H C.region) :
    (C.chart p hg Q w).pair true =
      Q.liftSection C.inside (generator D g C.inside p hg L r C.frame) C.pair :=
  (Q.adapted C.inside hg C.affine
    (generator D g C.inside p hg L r C.frame) C.pair C.second_pair).choose_spec.2

end
end EPI.Incidence.Coble.TwoWeights.Lift
