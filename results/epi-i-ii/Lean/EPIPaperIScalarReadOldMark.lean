import EPIPaperIScalarCentredPullback

/-! A single pair of centred residues determines the correct affine or infinite mark on the pulled-back family. -/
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
variable [IsSeparated (X ↘ Spec (.of K))] [IsIntegral X]
    (Q : Spec (.of (PowerSeries F)) ⟶ Y) (p : RationalSection K I)
    (eqn : p.x ≫ q = Spec.map (CommRingCat.ofHom (genericScalars F K)) ≫ Q)
    {A : Y.Modules} (j₀ : (pullback q).obj A ≅ H.obj)
    (B : OnTrait Q A) {v : Fin 3 → Γ(A,⊤)} {ξ : F}

include eqn in
theorem read_old_mark (l : IsUnit (δ 5)) (nz : ξ ≠ 0)
    {f : LineFrame H.obj U} (u : (U : Set X).Nonempty)
    (eq : f.Cubic (pullVia q j₀ ∘ v) (β ∘ δ))
    (a : ruling.Specializes ξ (B.read (v 0)) (B.read (v 1)) (B.read (v 2))) :
    ∃ n : Mark K, ReadsMark p (section_chart (R:=PowerSeries F) q β Q p eqn B.full)
      ((B.frame.onPreimage q).via j₀) (pullVia q j₀ ∘ v) n ∧ ruling.Marked ξ n := by
  have k := cubic_on_trait (R:=PowerSeries F) q β Q p eqn B.full B.frame j₀ genericScalars_injective f u eq
  obtain ⟨n,h,t⟩ := read_marked (K:=K) ruling l nz k a
  exact ⟨n,read_over_trait (R:=PowerSeries F) q β Q p eqn B.full B.frame j₀ v h,t⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
