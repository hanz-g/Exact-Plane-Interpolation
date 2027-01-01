import EPIPaperIScalarQuadraticRank

/-! Only three low degree systems enter the sufficient condition. The degree-N functional multiplier in row zero is A. The theta coefficient multiplier at degree d is normalized from its reciprocal. -/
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
local notation "X₀" => PowerSeries.X
variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    [Algebra F S] {q p A : Fˣ}

def normalFactor (A p : Fˣ) (N : ℕ) := A⁻¹ / (-p⁻¹)^N

def LineAtlas.LowThrough (r x N : ℕ) (S : Type*) [Field S] [Algebra K S] [Algebra F S]
    (q p A : Fˣ) : Prop :=
  ∃ u : FrameUnits S,
    (∀ j ≤ 1, c.quadraticAt u r j ≤ slice S r (germs q p ((-p⁻¹)^2 * p^j) 2)) ∧
    c.systemAt u r x (initial N) 0 ≤
      slice S r (germs q p (normalFactor A p N * (-p⁻¹)^(initial N)) (initial N))

theorem LineAtlas.of_windows (u : FrameUnits S)
    (w : ∀ i ≤ x+N, c.systemAt u r x N i ≤
      slice S r (germs q p (A⁻¹*p^i) N)) :
    c.MatchThrough r S q p A (x+N) N := by
  let f := u.φ.toRingHom.comp (PowerSeries.map (algebraMap K S))
  have l : f X₀ = u.φ X₀ := by simp [f]
  refine ⟨f,by rw [l];exact u.pointed,by rw [l];exact u.parameter,
    u.residual.val * u.trace.val^(N/2),u.ratio.val,
    u.residual.isUnit.mul (u.trace.isUnit.pow _),u.ratio.isUnit,?_⟩
  intro i z
  have h := window_member S (r:=r) (c.powerRead (x+N) i.val) u.φ (u.factor N i.val) z
  obtain ⟨y,j,k⟩ := w i.val (by omega) h
  refine ⟨y,j,?_⟩
  change ProductTest.project S r y = ProductTest.project S r (u.factor N i.val * f (c.read i z)) at k
  unfold FrameUnits.factor at k
  rw [mul_assoc,mul_comm (u.ratio.val^i.val)] at k
  exact (ProductTest.project_zero _).mp (by rw [_root_.map_sub,k,sub_self])

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
