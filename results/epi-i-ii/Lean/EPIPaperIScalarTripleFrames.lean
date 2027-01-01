import EPIPaperICommonGermTwoComparisons
import EPIEllipticTateLineThreeSystems

/-! A simultaneous basis of opens for three actual line bundles. Coordinates of a product are compatible even when the tensor products are associated differently. -/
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
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

variable {O : X.Opens} {V : X.Modules}
    {b : LineFrame T U} {b' : LineFrame T O} {e : LineFrame V U} {e' : LineFrame V O}
    {f : O ⟶ U} {a : Γ(X,O)}
open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j : ℕ}

structure TripleFrame (P M L : InvertibleSheaf X) where
  domain : X.Opens
  p : LineFrame P.obj domain
  d : LineFrame M.obj domain
  l : LineFrame L.obj domain

theorem triple_cover (P M L : InvertibleSheaf X) :
    Opens.IsBasis (Set.range (TripleFrame.domain (P:=P) (M:=M) (L:=L))) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hx => ?_
  obtain ⟨A,a,⟨p⟩⟩ := line_around P x
  obtain ⟨O,⟨v,rfl⟩,o,t⟩ := Opens.isBasis_iff_nbhd.mp (equal_cover M L)
    (show x ∈ A ⊓ U from ⟨a,hx⟩)
  exact ⟨_,⟨⟨_,p.restrict (homOfLE (t.trans inf_le_left)),v.p,v.l⟩,rfl⟩,o,t.trans inf_le_right⟩

theorem product_piece {Z : X.Modules} {g : LineFrame Z U} {g' : LineFrame Z O}
    {a' : Γ(X,O)} (h : b.transition b' f a) (k : e.transition e' f a')
    (l : g.transition g' f (a*a')) (x : Γ(T,⊤)) (y : Γ(V,⊤)) :
    Z.presheaf.map f.op ((b.read x * e.read y) • g.section₀) =
      (b'.read x * e'.read y) • g'.section₀ := by
  rw [Scheme.Modules.map_smul,h.read,k.read]
  change _ • (g.restrict f).section₀ = _
  rw [show (g.restrict f).section₀ = _ from l,← mul_smul,map_mul]
  congr 1
  ring

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
