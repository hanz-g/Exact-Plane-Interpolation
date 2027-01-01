import EPIPaperIScalarLineMonomials

/-! The n+1 projected sheaves are the actual tensor monomials, with no choices left in their Picard classes. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}


def scalarLine (P M L : InvertibleSheaf X) (n i : ℕ) :=
  ((powerLine P (n-i)).tensorProduct (powerLine M i)).tensorProduct L

def scalarBasis (p : LineFrame P.obj U) (d : LineFrame M.obj U) (l : LineFrame L.obj U)
    (n i : ℕ) : LineFrame (scalarLine P M L n i).obj U :=
  ((p.powLine (n-i)).mulLine (d.powLine i)).mulLine l

theorem scalar_basis_change {p : LineFrame P.obj U} {d : LineFrame M.obj U} {l : LineFrame L.obj U}
    {p' : LineFrame P.obj O} {d' : LineFrame M.obj O} {l' : LineFrame L.obj O}
    {f : O ⟶ U} {a b c : Γ(X,O)}
    (h : p.transition p' f a) (k : d.transition d' f b) (r : l.transition l' f c)
    (n i : ℕ) :
    (scalarBasis p d l n i).transition (scalarBasis p' d' l' n i) f (a^(n-i)*b^i*c) :=
  ((h.power _).prodLine (k.power _)).prodLine r

theorem scalar_class (P M L : InvertibleSheaf X) (n i : ℕ) :
    LineBundleClass.mk (scalarLine P M L n i) =
      LineBundleClass.mk P ^ (n-i) * LineBundleClass.mk M ^ i * LineBundleClass.mk L := by
  rw [scalarLine,LineBundleClass.mk_tensorProduct,LineBundleClass.mk_tensorProduct,
    powerLine_class,powerLine_class]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
