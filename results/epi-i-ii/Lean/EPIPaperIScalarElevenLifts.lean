import EPIPaperIScalarSmallJetMatch

/-! One common formal parameter lifts any number of small systems from precision eleven to all orders. Their local frames can be chosen independently. -/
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

include b h a hI hP in
theorem LineAtlas.eleven_lifts (hq : ‖(q:F)‖ < 1) (t : PSˣ)
    (l : ProductTest.window S 11 u.φ t.val (LinearMap.range c.cubicRead) ≤
      slice S 11 (germs q p ((-p⁻¹)^3) 3)) :
    ∃ (φ : PS →ₐ[S] PS), X₀ ∣ φ X₀ ∧ φ X₀ ∣ X₀ ∧
      ∀ (J : InvertibleSheaf X) (g : LineFrame J.obj c.domain) (d : ℕ) (e : Fˣ)
        (z : PS), IsUnit z → J.eulerDegree K = d → 2 ≤ d → d ≤ 4 →
        ProductTest.window S 11 u.φ z (LinearMap.range (c.expand g)) ≤
          slice S 11 (germs q p e d) →
        ∃ v : PSˣ, ∀ r, ProductTest.window S r φ v.val (LinearMap.range (c.expand g)) ≤
          slice S r (germs q p e d) := by
  have k := c.small_jets u b h D a hI (H:=powerLine P 3) (c.p.powLine 3) hq t.isUnit
    (d:=3) (by rw [cubic_degree hP];norm_num) (by decide) (by decide) l
  have m := c.eleven_products u D a hI hP (J:=powerLine P 3) (c.p.powLine 3) t.isUnit
    t.isUnit (by rw [cubic_degree hP];norm_num)
  obtain ⟨σ,w⟩ := rectify hq S k m
  have y := pointed_comp σ u.pointed u.parameter
  refine ⟨_,y.1,y.2,?_⟩
  intro J g d e z j f l q' n
  have i := c.small_jets u b h D a hI (H:=J) g hq j f (by omega) (by omega) n
  have r := c.eleven_products u D a hI hP (J:=J) g t.isUnit j (by rw [f];omega)
  obtain ⟨v,p⟩ := w _ d e l q' r i
  obtain ⟨s,hs⟩ := j
  exact ⟨v * Units.map σ.toMonoidHom s,fun r => by
    change ProductTest.window S r _ (v.val * σ s.val) _ ≤ _
    rw [hs]
    exact pass_window r σ p⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
