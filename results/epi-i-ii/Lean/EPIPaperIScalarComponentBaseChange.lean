import EPIPaperIScalarAlongComposite

/-! Read on an ambient surface, then pull back to the two-gon -/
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

def TwoEnds.post (D : TwoEnds K X Y Z) (k : X ⟶ W) : TwoEnds K W Y Z where
  left := D.left ≫ k
  right := D.right ≫ k
  first := D.first
  second := D.second
  meet l := by rw [← Category.assoc,D.meet,Category.assoc]
  scalarL := D.scalarL
  scalarR := D.scalarR

def TwoEnds.swap (D : TwoEnds K X Y Z) : TwoEnds K X Z Y where
  left := D.right
  right := D.left
  first := D.second
  second := D.first
  meet l := (D.meet l).symm
  scalarL := D.scalarR
  scalarR := D.scalarL

theorem TwoEnds.Transport.swap (d : D.swap.Transport H b a) : D.Transport H a b := by
  obtain ⟨M,N,y,i,j,z⟩ := d
  refine ⟨M,N,y,j,i,fun l => ?_⟩
  obtain ⟨U,s,t,m,n⟩ := z l
  exact ⟨U,s,t,n,m⟩

theorem TwoEnds.Transport.pull {k : X ⟶ W} {J : LineBundleClass W}
    (d : (D.post k).Transport J a b) :
    D.Transport (LineBundleClass.pullback k J) a b := by
  obtain ⟨M,N,rfl,i,j,z⟩ := d
  rw [LineBundleClass.pullback_div,LineBundleClass.pullback_mk,LineBundleClass.pullback_mk]
  refine ⟨_,_,rfl,componentIso (q:=k) (k:=D.left) i,componentIso (q:=k) (k:=D.right) j,fun l => ?_⟩
  obtain ⟨U,s,t,m,n⟩ := z l
  exact ⟨_,s.onPreimage k,t.onPreimage k,Along.ambient (k:=D.left) m,Along.ambient (k:=D.right) n⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
