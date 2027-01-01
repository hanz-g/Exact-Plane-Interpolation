import EPIPaperIScalarPoleBasis

/-! From two local evaluation calculations and one equation on any dense chart, obtain all Taylor rows and both incidence conditions for the primitive marked model. -/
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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open CurveEuler (HasGenus)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1)
    (hL : L.eulerDegree K = -(x:ℤ))
variable {v : Fin 3 → Γ((powerLine M 3).obj,⊤)}
    {δ : Fin 6 → K} {n : Mark S}
local notation "ι" => algebraMap K S
local notation "res" => PowerSeries.constantCoeff

include b h hP hM hL in
theorem LineAtlas.primitive_of_poles (o : PoleTest K S v M)
    (q : MarkedFibre K v (scalarLine P M L (x+1) 1) n)
    {p : LineFrame (powerLine M 3).obj U} (u : (U : Set X).Nonempty)
    (h₀ : p.Cubic v δ)
    {a d : S} (k : MarkValues (some (a,d))
      (ι (res (c.originRead (v 0)))) (ι (res (c.originRead (v 1))))
      (ι (res (c.originRead (v 2))))) :
    ∃ m : c.PrimitiveModel S x (ι ∘ δ), m.xP = a ∧ m.yP = d ∧ m.other = n := by
  obtain ⟨t,g,r⟩ := marked_dimensions b h hP hM hL
  obtain ⟨k₀,k₁,k₂⟩ := k
  have nz : v 0 ≠ 0 := by
    intro e
    rw [e,map_zero,map_zero,map_zero] at k₀
    exact k₀ rfl
  let l := o.basis nz t
  have hl : ⇑l = v := o.basis_eq nz t
  have hm := o.mark
  have he := c.cubic_on_branch u h₀
  rw [← hl] at hm q he k₁ k₂
  exact ⟨c.fromSections l hm q he a d k₁ k₂ g r,rfl,rfl,rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
