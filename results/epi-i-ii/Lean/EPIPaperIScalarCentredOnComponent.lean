import EPIPaperIScalarReadOnCompleteCurve

/-! Global constancy on a component puts both centred coordinates into its ideal on every smaller chart. -/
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
variable (π : Y ⟶ Spec (.of R)) {W : Y.Opens} {A : Y.Modules}

local notation "v₀" => poleNet M₀ z a d
variable (k : W ≤ M₀.obj.nonvanishingLocus z)





theorem zero_on_smaller {V U : Y.Opens} (i : V ⟶ U) (h : ⊤ ≤ q ⁻¹ᵁ U)
    {s : Γ(Y,U)} (hs : q.appLE U ⊤ h s = 0) :
    q.app V (Y.presheaf.map i.op s) = 0 := by
  have a := q.map_appLE (U:=V) (V:=q ⁻¹ᵁ V) le_rfl i.op
  have b := q.appLE_map h (homOfLE (le_top (a:=q ⁻¹ᵁ V))).op
  rw [q.appLE_eq_app] at a
  rw [← CommRingCat.comp_apply, a, ← b, CommRingCat.comp_apply, hs, map_zero]

theorem poleField_restrict_zero (hTop : ⊤ ≤ q ⁻¹ᵁ U₀) (i : Fin 3) (r : R)
    (hs : q.appLE U₀ ⊤ hTop ((poleChartFrame M₀ z 3 (by decide)).read (v₀ i)
      - openCoeff π U₀ r) = 0) :
    q.app W (poleField M₀ z a d k i - openCoeff π W r) = 0 := by
  have h := zero_on_smaller q (homOfLE k) hTop hs
  rw [map_sub (Y.presheaf.map (homOfLE k).op).hom,openCoeff_restrict] at h
  unfold poleField affinePoleFrame
  rw [LineFrame.restrict_value]
  exact h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
