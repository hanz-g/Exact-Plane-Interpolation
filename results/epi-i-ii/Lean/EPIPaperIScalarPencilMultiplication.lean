import EPIPaperIScalarQuadraticMonomial

/-! Products in the marked local coordinate. Each degree has its own vector space of global sections on the same original curve. -/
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

def LineAtlas.expand {W : X.Modules} (g : LineFrame W c.domain) :
    Γ(W,⊤) →ₗ[K] PowerSeries K where
  toFun x := c.t.taylor c.b (g.read x)
  map_add' := by
    intro x y
    simp only [LineFrame.read,map_add]
  map_smul' := by
    intro r x
    change c.t.taylor c.b (g.read (baseRingToGlobalSections K X r • x)) = _
    rw [LineFrame.read_smul]
    exact _root_.map_smul (c.t.taylor c.b) r (g.read x)

def LineAtlas.quadRead (j : ℕ) :=
  c.expand (quadraticBasis c.p c.d j)

def LineAtlas.powerRead (m i : ℕ) :=
  c.expand (scalarBasis c.p c.d c.l m i)

theorem LineAtlas.multiply_read (hi : i ≤ m) (hj : j ≤ 2) :
    LinearMap.range (c.quadRead j) * LinearMap.range (c.powerRead m i) ≤
      LinearMap.range (c.powerRead (m+2) (i+j)) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  obtain ⟨z,h⟩ := multiply_global hi hj x y
  let A : TripleFrame P M L := ⟨c.domain,c.p,c.d,c.l⟩
  exact ⟨z,(congrArg (c.t.taylor c.b) (h A)).trans (_root_.map_mul _ _ _)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
