import EPIPaperIScalarOtherOldMark

/-! An old label is supplied by a marked section and the two centred readings. Frame choices at different points are independent. -/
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
variable {A : Y.Modules} (v : Fin 3 → Γ(A,⊤)) (p : RationalSection K I)

def OldSpecialization (ξ : F) : Prop :=
  ∃ (Q : Spec (.of (PowerSeries F)) ⟶ Y),
    p.x ≫ q = Spec.map (CommRingCat.ofHom β) ≫ Q ∧
    ∃ B : OnTrait Q A, ruling.Specializes ξ (B.read (v 0)) (B.read (v 1)) (B.read (v 2))

variable {D : Scheme.{u}} [D.Over (Spec (.of F))] [IsSeparated (D ↘ Spec (.of F))]
    {J₀ : D.IdealSheafData} {E₀ : InvertibleSheaf D}
    (g : D ⟶ Y) (p₀ : RationalSection F J₀)
    (j : (pullback g).obj A ≅ E₀.obj)
    (π : Y ⟶ Spec (.of (PowerSeries F)))

theorem old_specialization [SheafOfModules.isInvertible Y A]
    (Q : Spec (.of (PowerSeries F)) ⟶ Y)
    (s : Q ≫ π = 𝟙 _) (c : p.x ≫ q = Spec.map (CommRingCat.ofHom β) ≫ Q)
    (r : p₀.x ≫ g = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=F))) ≫ Q)
    {ξ : F} (y : ReadsPair p₀ (pullVia g j (centreSection π v 1 b.r))
      (pullVia g j (centreSection π v 2 b.s))
      (MarkedCubic.value ruling.X ξ 1) (MarkedCubic.value ruling.Y ξ 1))
    : OldSpecialization q ruling v p ξ := by
  obtain ⟨B⟩ := on_trait Q (⟨A,inferInstance⟩ : InvertibleSheaf Y)
  exact ⟨Q,c,B,specializes_of_pair g Q p₀ r j π s ruling v y B⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
