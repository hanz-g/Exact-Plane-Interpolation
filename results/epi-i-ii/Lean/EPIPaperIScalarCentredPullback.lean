import EPIPaperIScalarUnitAtPoint

/-! Read the two centred sections on the old component in any frame. Their common factor is preserved up to a single unit after return to the full trait. -/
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
open EPI.CobleOppositeRuling
variable [IsSeparated (X ↘ Spec (.of K))]
    (Q : Spec (.of (PowerSeries K)) ⟶ Y) (p : RationalSection K I)
    (cmp : p.x ≫ q = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))) ≫ Q)
    {A : Y.Modules} (j₀ : (pullback q).obj A ≅ H.obj)
    (π : Y ⟶ Spec (.of (PowerSeries K))) (secQ : Q ≫ π = 𝟙 _)
    {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries K}
    {b : RawContacts δ R} (ruling : OldRuling b)
local notation "res" => (PowerSeries.constantCoeff (R:=K))

def centreSection (v : Fin 3 → Γ(A,⊤)) (i : Fin 3) (a : PowerSeries K) : Γ(A,⊤) :=
  v i - ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ π.appTop) a • v 0

include cmp secQ in
theorem specializes_of_pair (v : Fin 3 → Γ(A,⊤)) {ξ : K}
    (h : ReadsPair p (pullVia q j₀ (centreSection π v 1 b.r))
      (pullVia q j₀ (centreSection π v 2 b.s))
      (MarkedCubic.value ruling.X ξ 1) (MarkedCubic.value ruling.Y ξ 1)) (B : OnTrait Q A) :
    ruling.Specializes ξ (B.read (v 0)) (B.read (v 1)) (B.read (v 2)) := by
  let u := section_chart (R:=PowerSeries K) q res Q p cmp B.full
  let f := (B.frame.onPreimage q).via j₀
  have t (i : Fin 3) (r : PowerSeries K) :
      p.residue u (f.read (pullVia q j₀ (centreSection π v i r))) =
        res (B.read (v i) - r * B.read (v 0)) := by
    rw [← B.translate π secQ]
    exact trace_value (R:=PowerSeries K) q res Q p cmp B.full B.frame j₀ (centreSection π v i r)
  obtain ⟨d,h₀,a₁,a₂⟩ := h.every_frame u f
  exact ⟨d,h₀,(t 1 b.r).symm.trans a₁,(t 2 b.s).symm.trans a₂⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
