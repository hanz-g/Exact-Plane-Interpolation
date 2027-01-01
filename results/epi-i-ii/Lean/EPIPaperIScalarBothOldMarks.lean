import EPIPaperIScalarOldSpecialization

/-! Assemble both old marks on exactly the same cubic system, with no affine hypothesis on the second section. -/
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
open scoped LaurentSeries
variable {F : Type u} [Field F] [Algebra (LaurentSeries F) K]
    {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries F}
    {b : RawContacts δ R} (ruling : OldRuling b)
local notation "β" => genericScalars F K
variable [IsProper (X ↘ Spec (.of K))] [IsIntegral X]
    {A : Y.Modules} {v : Fin 3 → Γ(A,⊤)} {ξ η : F}
    {J₁ : X.IdealSheafData} (p : RationalSection K I) (r : RationalSection K J₁)
    (j : (pullback q).obj A ≅ (powerLine M 3).obj)
    {n : ℕ} {t : Γ((scalarLine P M L (n+1) 1).obj,⊤)}
    {f : LineFrame (powerLine M 3).obj U}
open CurveEuler (HasGenus)
variable [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (gen : HasGenus (X ↘ Spec (.of K)) 1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1)
    (hL : L.eulerDegree K = -(n:ℤ))

include gen hP hM hL in
theorem LineAtlas.from_old_marks (l : IsUnit (δ 5)) (nz : ξ ≠ 0) (sep : ξ ≠ ruling.origin)
    (nz' : η ≠ 0) (u : (U : Set X).Nonempty)
    (eq : f.Cubic (pullVia q j ∘ v) (β ∘ δ))
    (o : PoleTest K K (pullVia q j ∘ v) M)
    (a : OldSpecialization q ruling v p ξ)
    (d : OldSpecialization q ruling v r η)
    (nt : t ≠ 0)
    (zero : r.x (IsLocalRing.closedPoint K) ∉
      (scalarLine P M L (n+1) 1).obj.nonvanishingLocus t) :
    ∃ m : c.PrimitiveModel K n (β ∘ δ),
      ruling.Section ξ m.xP m.yP ∧ ruling.Marked η m.other := by
  obtain ⟨Q,e,B,y⟩ := a
  obtain ⟨Q',e',B',y'⟩ := d
  obtain ⟨x,y,h,s⟩ := c.traced_mark q ruling Q p e B j l nz sep u eq y
  obtain ⟨k,k₀,k₁⟩ := residual_mark q ruling Q' r e' j B' l nz' u eq y' nt zero
  obtain ⟨m,g₁,g₂,g₃⟩ := c.primitive_of_poles p.base gen hP hM hL o k₀ u eq
    (a:=x) (d:=y) h
  refine ⟨m,?_,?_⟩
  · rw [g₁,g₂]
    exact s
  · rw [g₃]
    exact k₁

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
