import EPIPaperIScalarAlongReparametrize
import EPIPaperIScalarComponentBaseChange

/-! Descend simultaneous readings through a reparametrized right component -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}

variable {W : Scheme.{u}}

def changeRight {s : Z ⟶ X} {j : W ⟶ X} (k : Z ⟶ W) (e : s = k ≫ j)
    (i : (pullback j).obj M ≅ (pullback j).obj N) :
    (pullback s).obj M ≅ (pullback s).obj N := by
  subst s
  exact parametrizedIso k i

theorem Along.change_right {s : Z ⟶ X} {j : W ⟶ X} {v : SpecOf K ⟶ Z}
    {i : (pullback j).obj M ≅ (pullback j).obj N}
    {k : Z ⟶ W} (e : s = k ≫ j) (d : Along j (v ≫ k) i f g r) :
    Along s v (changeRight k e i) f g r := by
  subst s
  exact d.parametrize

theorem TwoEnds.Transport.recover {E : TwoEnds K X Y W} (k : Z ⟶ W)
    (hl : D.left = E.left) (hr : D.right = k ≫ E.right)
    (fl : ∀ b, D.first b = E.first b) (fr : ∀ b, D.second b ≫ k = E.second b)
    (d : E.Transport H a b) : D.Transport H a b := by
  obtain ⟨M,N,e,i,j,z⟩ := d
  have h : ∃ l : (pullback D.left).obj M.obj ≅ (pullback D.left).obj N.obj,
      ∀ (t : Bool) (U : X.Opens) (s : LineFrame M.obj U) (w : LineFrame N.obj U),
        Along E.left (E.first t) i s w (a t) → Along D.left (D.first t) l s w (a t) := by
    rw [hl]
    simp only [fl]
    exact ⟨i,fun _ _ _ _ u => u⟩
  obtain ⟨l,h⟩ := h
  refine ⟨M,N,e,l,changeRight k hr j,fun t => ?_⟩
  obtain ⟨U,s,w,m,n⟩ := z t
  refine ⟨U,s,w,h t U s w m,Along.change_right hr ?_⟩
  rw [fr]
  exact n

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
