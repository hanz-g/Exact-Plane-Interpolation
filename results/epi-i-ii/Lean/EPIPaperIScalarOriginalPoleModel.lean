import EPIPaperIScalarPoleSpecialization

/-! From the three original sections to a primitive model. The pole, P and the dense cubic relation are read on different opens. -/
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

include j₀ base gen hP hM hL in
theorem LineAtlas.from_original_net
    (hz : o ∉ M₀.obj.nonvanishingLocus z)
    (ha : o ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus a)
    (hd : o ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus d)
    (u : (I.support : Set X) ⊆ (q ⁻¹ᵁ U₀ : X.Opens))
    {δ : Fin 6 → K}
    (eq : (genericPoleFrame q M₀ z i).Cubic (genericPoleNet q M₀ z a d i) δ)
    {n : Mark K}
    (h : MarkedFibre K (genericPoleNet q M₀ z a d i) (scalarLine P M L (x+1) 1) n) :
    ∃ m : c.PrimitiveModel K x δ,
      (m.xP,m.yP) = poleMark q M₀ z a d p u ∧ m.other = n := by
  have ne : ((q ⁻¹ᵁ U₀ : X.Opens) : Set X).Nonempty :=
    ⟨_,p.full u (Opens.mem_top (IsLocalRing.closedPoint K))⟩
  have : Nontrivial Γ(X,q ⁻¹ᵁ U₀) := by
    refine nontrivial_of_ne 1 0 fun e => ?_
    have t := congrArg (p.residue u) e
    simp at t
  obtain ⟨t⟩ := generic_pole_test q M₀ z a d i j₀ O base hz ha hd
  have k := c.taylor_mark (poleMark_spec q M₀ z a d i p u)
  obtain ⟨m,e₁,e₂,e₃⟩ := c.primitive_of_poles base gen hP hM hL t h ne eq k
  exact ⟨m,Prod.ext e₁ e₂,e₃⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
