import EPIPaperIScalarPoleRelation

/-! The original equation and the marked section over the trait supply the entire primitive system once the other degree-one mark is read. -/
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
open TauCeti.AlgebraicGeometry
open EPI.NativeConormalRatio
variable {Y : Scheme.{u}} (q : X ⟶ Y) (M₀ : InvertibleSheaf Y)
    (z : Γ(M₀.obj,⊤))
    (a : Γ((M₀.objTensorPow 2).obj,⊤)) (d : Γ((M₀.objTensorPow 3).obj,⊤))
variable (i : (pullback q).obj (M₀.objTensorPow 3).obj ≅ (powerLine M 3).obj)
open Branch Lift
variable {R : Type u} [CommRing R] (β : R →+* K)
    (Q : Spec (.of R) ⟶ Y) (p : RationalSection K I)
    (eqn : p.x ≫ q = Spec.map (CommRingCat.ofHom β) ≫ Q)
local notation "U₀" => M₀.obj.nonvanishingLocus z
variable (j₀ : (pullback q).obj M₀.obj ≅ M.obj)
    (O : Copies.SpecOf K ⟶ X) (base : O ≫ (X ↘ Spec (.of K)) = 𝟙 _)
local notation "o" => (O ≫ q) (IsLocalRing.closedPoint K)
open CurveEuler (HasGenus)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (gen : HasGenus (X ↘ Spec (.of K)) 1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1)
    (hL : L.eulerDegree K = -(x:ℤ))
variable (π : Y ⟶ Spec (.of R)) {δ : Fin 6 → R}

include j₀ base gen hP hM hL eqn in
theorem LineAtlas.from_trait
    (k : q ≫ π = (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom β))
    (hz : o ∉ M₀.obj.nonvanishingLocus z)
    (ha : o ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus a)
    (hd : o ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus d)
    (w : ⊤ ≤ Q ⁻¹ᵁ U₀) (l : PoleRelation M₀ z a d π δ) {n : Mark K}
    (h : MarkedFibre K (genericPoleNet q M₀ z a d i) (scalarLine P M L (x+1) 1) n) :
    ∃ m : c.PrimitiveModel K x (β ∘ δ),
      (m.xP,m.yP) = Prod.map β β (traitMark M₀ z a d Q w) ∧ m.other = n := by
  have u := section_chart q β Q p eqn w
  obtain ⟨m,e,t⟩ := c.from_original_net q M₀ z a d i p j₀ O base gen hP hM hL hz ha hd u
    (l.on_fibre q i β k) h
  exact ⟨m,e.trans (poleMark_base q M₀ z a d β Q p eqn w u),t⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
