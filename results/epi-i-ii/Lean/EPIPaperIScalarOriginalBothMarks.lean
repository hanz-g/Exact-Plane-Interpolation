import EPIPaperIScalarBothOldMarks

/-! Recover a primitive geometric model from the native pole sections and both marked trait specializations. No basis, point on the cubic or homogeneous equation on the generic fibre is supplied. -/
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
    {ξ η : F}
    {J₁ : X.IdealSheafData} (p : RationalSection K I) (r : RationalSection K J₁)
    {n : ℕ} {t : Γ((scalarLine P M L (n+1) 1).obj,⊤)}
open CurveEuler (HasGenus)
variable [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (gen : HasGenus (X ↘ Spec (.of K)) 1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1)
    (hL : L.eulerDegree K = -(n:ℤ))
variable (j₀ : (pullback q).obj M₀.obj ≅ M.obj)
    (O : Copies.SpecOf K ⟶ X) (base : O ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (π : Y ⟶ Spec (.of (PowerSeries F)))
local notation "o" => (O ≫ q) (IsLocalRing.closedPoint K)

include gen hP hM hL base j₀ in
theorem LineAtlas.original_marked
    (l : IsUnit (δ 5)) (nz : ξ ≠ 0) (sep : ξ ≠ ruling.origin) (nz' : η ≠ 0)
    (k : q ≫ π = (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom β))
    (hz : o ∉ M₀.obj.nonvanishingLocus z)
    (ha : o ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus a)
    (hd : o ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus d)
    (nu : q.pullbackSections M₀.obj ⊤ z ≠ 0)
    (h : PoleRelation M₀ z a d π δ)
    (sP : OldSpecialization q ruling (poleNet M₀ z a d) p ξ)
    (sQ : OldSpecialization q ruling (poleNet M₀ z a d) r η)
    (nt : t ≠ 0)
    (zero : r.x (IsLocalRing.closedPoint K) ∉
      (scalarLine P M L (n+1) 1).obj.nonvanishingLocus t) :
    ∃ m : c.PrimitiveModel K n (β ∘ δ),
      ruling.Section ξ m.xP m.yP ∧ ruling.Marked η m.other := by
  obtain ⟨j⟩ := generic_power_iso q M₀ j₀ 3
  have u := generic_open q M₀ z nu
  have : Nonempty (q ⁻¹ᵁ M₀.obj.nonvanishingLocus z) := Set.nonempty_coe_sort.mpr u
  obtain ⟨o'⟩ := generic_pole_test q M₀ z a d j j₀ O base hz ha hd
  have eq := h.on_fibre q j β k
  exact c.from_old_marks q ruling p r j gen hP hM hL l nz sep nz' u
    eq o' sP sQ nt zero

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
