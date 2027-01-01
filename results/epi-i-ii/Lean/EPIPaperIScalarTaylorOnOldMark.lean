import EPIPaperIScalarReadOldMark

/-! The affine branch mark and the old label are computed by the same triple. Only the old coordinate is required to differ from the origin. -/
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
    (Q : Spec (.of (PowerSeries F)) ⟶ Y) (p : RationalSection K I)
    (eqn : p.x ≫ q = Spec.map (CommRingCat.ofHom (genericScalars F K)) ≫ Q)
    {A : Y.Modules} (j₀ : (pullback q).obj A ≅ H.obj)
    (B : OnTrait Q A) {v : Fin 3 → Γ(A,⊤)} {ξ : F}
local notation "res" => PowerSeries.constantCoeff

include eqn in
theorem LineAtlas.traced_mark (j : (pullback q).obj A ≅ (powerLine M 3).obj)
    (l : IsUnit (δ 5)) (nz : ξ ≠ 0) (sep : ξ ≠ ruling.origin)
    {f : LineFrame (powerLine M 3).obj U} (u : (U : Set X).Nonempty)
    (eq : f.Cubic (pullVia q j ∘ v) (β ∘ δ))
    (a : ruling.Specializes ξ (B.read (v 0)) (B.read (v 1)) (B.read (v 2))) :
    let τ := fun i => res (c.originRead (pullVia q j (v i)))
    ∃ x y : K, MarkValues (some (x,y)) (τ 0) (τ 1) (τ 2) ∧ ruling.Section ξ x y := by
  obtain ⟨n,h,t⟩ := read_old_mark q ruling Q p eqn j B l nz u eq a
  have k := c.taylor_mark (v:=pullVia q j ∘ v) (p:=p) (n:=n) h
  cases n with
  | none => exact (sep t).elim
  | some n =>
    obtain ⟨x,y⟩ := n
    exact ⟨x,y,k,t⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
