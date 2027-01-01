import EPIPaperIScalarHomogeneousMark

/-! The dense cubic equation pulls back to every marked trait by an injective scalar map, without a regularity assumption on the total scheme. -/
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
variable [IsSeparated (X ↘ Spec (.of K))]
    {W : Y.Opens} (w : ⊤ ≤ Q ⁻¹ᵁ W) {A : Y.Modules}
    (e : LineFrame A W) (j₀ : (pullback q).obj A ≅ H.obj)

include eqn in
theorem cubic_on_trait [IsIntegral X] (b : Function.Injective β)
    {v : Fin 3 → Γ(A,⊤)} {δ : Fin 6 → R} (f : LineFrame H.obj U)
    (hu : (U : Set X).Nonempty) (l : f.Cubic (pullVia q j₀ ∘ v) (β ∘ δ)) :
    raw δ (traitValue Q w e (v 0)) (traitValue Q w e (v 1))
      (traitValue Q w e (v 2)) = 0 := by
  have u := section_chart q β Q p eqn w
  have n : ((q ⁻¹ᵁ W : X.Opens) : Set X).Nonempty :=
    ⟨_,p.full u (Opens.mem_top (IsLocalRing.closedPoint K))⟩
  let g := (e.onPreimage q).via j₀
  have k := l.dense hu g n
  let r := p.residue u
  have y : r.toRingHom ∘ (algebraMap K Γ(X,q ⁻¹ᵁ W) ∘ β ∘ δ) = β ∘ δ :=
    funext fun a => r.commutes (β (δ a))
  have t (s) : r.toRingHom (g.read (pullVia q j₀ s)) = β (traitValue Q w e s) :=
    trace_value q β Q p eqn w e j₀ s
  unfold LineFrame.Cubic at k
  have z := congrArg r.toRingHom k
  rw [map_raw,y,map_zero] at z
  apply b
  rw [map_raw,map_zero,← t,← t,← t]
  exact z

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
