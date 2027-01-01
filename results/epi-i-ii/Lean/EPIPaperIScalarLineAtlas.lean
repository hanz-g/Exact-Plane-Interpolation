import EPIPaperIScalarNormalize

/-! Independent scalar readings in any three compatible local frames. This data makes no reference to a rank-two bundle or either of its maps. -/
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

variable (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj)

variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData}

attribute [local instance] openAlgebra

open EPI.Elliptic.Scalar


structure LineAtlas (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (I : X.IdealSheafData) (P M L : InvertibleSheaf X) where
  t : Branch.AtTrace (K:=K) I K
  domain : X.Opens
  affine : IsAffineOpen domain
  b : t.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ domain
  p : LineFrame P.obj domain
  d : LineFrame M.obj domain
  l : LineFrame L.obj domain

variable (c : LineAtlas K I P M L)

def LineAtlas.read (i : Fin (m+1)) :
    Γ((scalarLine P M L m i.val).obj,⊤) →ₗ[K] PowerSeries K where
  toFun x := c.t.taylor c.b ((scalarBasis c.p c.d c.l m i.val).read x)
  map_add' := by
    intro x y
    simp only [LineFrame.read,map_add]
  map_smul' := by
    intro r x
    let e := scalarBasis c.p c.d c.l m i.val
    change c.t.taylor c.b (e.read (baseRingToGlobalSections K X r • x)) = _
    rw [LineFrame.read_smul]
    exact _root_.map_smul (c.t.taylor c.b) r (e.read x)

def LineAtlas.rows (m : ℕ) : scalarSections P M L m →ₗ[K] (Fin (m+1) → PowerSeries K) :=
  LinearMap.pi fun i => (c.read i).comp (LinearMap.proj i)

def LineAtlas.matrix (m : ℕ) (l : ℕ → ℤ) := jets (weights m l) 1 (c.rows m)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
