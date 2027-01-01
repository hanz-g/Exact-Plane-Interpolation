import EPIPaperIScalarLinear
import EPIEllipticScalarJetLift

/-! Evaluation on the actual formal branch takes the projected global coordinates to the two-projection polynomial. -/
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

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar (pair pair_change pair_smul pair_add map_pair)
variable {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
variable {C A : Chart j q L.obj}

variable [V.IsQuasicoherent] (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj)

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData}

attribute [local instance] openAlgebra
variable (t : Branch.AtTrace (K:=K) I S) (B : Chart j q L.obj)
    (b : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ B.domain)
    (p : LineFrame P.obj B.domain)


omit [V.IsQuasicoherent] in
def scalarRead (t : Branch.AtTrace (K:=K) I S) (B : Chart j q L.obj)
    (b : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ B.domain)
    (p : LineFrame P.obj B.domain) (m : ℕ) :
    scalarSections P M L m →ₗ[K] (Fin (m+1) → PowerSeries S) where
  toFun x i := t.taylor b ((B.targetBasis p i).read (x i))
  map_add' := by
    intro x y
    funext i
    simp only [LineFrame.read,Pi.add_apply,map_add]
  map_smul' := by
    intro r x
    funext i
    change t.taylor b ((B.targetBasis p i).read (baseRingToGlobalSections K X r • x i)) = _
    rw [LineFrame.read_smul]
    exact _root_.map_smul (t.taylor b) r ((B.targetBasis p i).read (x i))

def Chart.factorAt (t : Branch.AtTrace (K:=K) I S) (B : Chart j q L.obj)
    (b : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ B.domain)
    (p : LineFrame P.obj B.domain) (g : V ⟶ P.obj) (i : Bool) :=
  t.read b (p.valueOf g (B.pair i))

theorem scalar_read_project (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    scalarRead t B b p m (projections h g K m L s) =
      EPI.Elliptic.Scalar.tuple (B.factorAt t b p g false) (B.factorAt t b p g true)
        (germRows t B b m s) := by
  funext i
  change t.read b ((B.targetBasis p i).read (scalarSection h g s i)) = _
  rw [scalar_read,Chart.scalarEntry,map_pair]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
