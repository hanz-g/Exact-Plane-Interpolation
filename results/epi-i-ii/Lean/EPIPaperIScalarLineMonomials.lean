import EPIPaperIScalarFrameProducts

/-! Build the target invertible sheaves and frames by tensoring the actual given generators. -/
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


def LineFrame.mulLine (e : LineFrame M.obj U) (d : LineFrame L.obj U) :
    LineFrame (M.tensorProduct L).obj U :=
  (Lift.together e d).via (M.tensorProductObjIso L).symm

def powerLine (M : InvertibleSheaf X) : ℕ → InvertibleSheaf X
  | 0 => .trivial X
  | n+1 => (powerLine M n).tensorProduct M

def LineFrame.powLine (e : LineFrame M.obj U) : (n : ℕ) → LineFrame (powerLine M n).obj U
  | 0 => (unitFrame U).via (InvertibleSheaf.trivialObjIsoUnit X).symm
  | n+1 => LineFrame.mulLine (LineFrame.powLine e n) e

theorem LineFrame.transition.prodLine {e : LineFrame M.obj U} {e' : LineFrame M.obj O}
    {d : LineFrame L.obj U} {d' : LineFrame L.obj O} {f : O ⟶ U} {a b : Γ(X,O)}
    (h : e.transition e' f a) (k : d.transition d' f b) :
    (e.mulLine d).transition (e'.mulLine d') f (a*b) :=
  (h.mul k).via (M.tensorProductObjIso L).symm

theorem unit_transition (f : O ⟶ U) : (unitFrame U).transition (unitFrame O) f 1 := by
  change X.presheaf.map f.op (1 : Γ(X,U)) = (1:Γ(X,O))*1
  simp

theorem LineFrame.transition.power {e : LineFrame M.obj U} {e' : LineFrame M.obj O}
    {f : O ⟶ U} {a : Γ(X,O)} (h : e.transition e' f a) (n : ℕ) :
    (e.powLine n).transition (e'.powLine n) f (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (unit_transition f).via (InvertibleSheaf.trivialObjIsoUnit X).symm
  | succ n ih =>
    rw [pow_succ]
    exact ih.prodLine h

theorem powerLine_class (M : InvertibleSheaf X) (n : ℕ) :
    LineBundleClass.mk (powerLine M n) = LineBundleClass.mk M ^ n := by
  induction n with
  | zero => rw [powerLine,LineBundleClass.mk_trivial,pow_zero]
  | succ n ih => rw [powerLine,LineBundleClass.mk_tensorProduct,ih,pow_succ]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
