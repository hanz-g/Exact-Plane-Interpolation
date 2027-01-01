import EPIPaperIScalarClassFrame

/-! Comparison for a line bundle class. One representative in a local frame suffices because all other choices differ by multiplication by a unit. -/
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

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
local notation "PS" => PowerSeries S
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)

structure LineAtlas.ClassImage (q p : Fˣ) (G : LineBundleClass X) (A : Fˣ) (d : ℕ) : Prop where
  degree : LineBundleClass.eulerDegree K G = d
  witness : ∃ (H : InvertibleSheaf X) (g : LineFrame H.obj c.domain) (t : PSˣ),
    LineBundleClass.mk H = G ∧
      ProductTest.window S 11 u.φ t.val (LinearMap.range (c.expand g)) = shortImage S q p A d

variable {c u}

omit [CompleteSpace F] in
theorem LineAtlas.ClassImage.choose (m : c.ClassImage u q p G A d) (f : LineFrame J.obj c.domain)
    (e : LineBundleClass.mk J = G) :
    ∃ t : PSˣ, ProductTest.window S 11 u.φ t.val (LinearMap.range (c.expand f)) ≤
        shortImage S q p A d := by
  obtain ⟨H,g,t,k,h⟩ := m.witness
  obtain ⟨a,r,l⟩ := c.exchange (H:=J) (J:=H) f g (e.trans k.symm)
  obtain ⟨b,z⟩ := (r.map (PowerSeries.map (algebraMap K S))).map u.φ
  refine ⟨t*b,?_⟩
  rw [Units.val_mul,z,← h]
  exact window_change _ _ a l

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
