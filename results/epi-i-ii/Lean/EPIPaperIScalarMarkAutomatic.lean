import EPIPaperIScalarReadPencil

/-! The crossing pencil is automatic once the degree-three net agrees. Its hyperplane is read off from the constant coefficient on each side. -/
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
open CurveEuler (HasGenus)
variable (u : FrameUnits S)
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = -(x:ℤ))
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A : Fˣ}
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {c u} (l : c.CubicReading u q p) (hq : ‖(q:F)‖ < 1)

include a hI hP hq in
theorem LineAtlas.CubicReading.crossing
    (k : LineBundleClass.mk P * LineBundleClass.mk D.toInvertibleSheaf = 1) :
    l.AtPoint (LineBundleClass.mk P) (-p⁻¹) := by
  obtain ⟨s,v⟩ := c.simple_mark D a hI hP k
  obtain ⟨y,w,t,h⟩ := marked_hyperplane hq S ((-1)^3) p
  refine ⟨P,c.p,s,y,1,rfl,hP,le_rfl,v,w,t,?_⟩
  intro z j
  apply h _ (l.member z)
  have m : X₀ ∣ c.originRead z :=
    (v.positive (by decide)).trans (c.through_mark (H:=powerLine M 3) (E:=P) (c.d.powLine 3) c.p j)
  have f : X₀ ∣ u.base K X₀ := by simpa [FrameUnits.base] using u.pointed
  have u₀ := dvd_mul_of_dvd_right (f.trans (map_dvd (u.base K) m)) l.scale.val
  have y₀ : X₀^12 ∣ l.partner z - l.scale.val * u.base K (c.originRead z) :=
    (ProductTest.project_zero _).mp (by rw [map_sub,l.jets,sub_self])
  simpa using dvd_add ((dvd_pow_self X₀ (by decide : 12 ≠ 0)).trans y₀) u₀

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
