import EPIPaperICommonApplicationActualDualRead

/-! Coordinates of the actual pole net on every open contained in the pole chart. -/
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
variable (π : Y ⟶ Spec (.of R)) {W : Y.Opens} {A : Y.Modules}

local notation "v₀" => poleNet M₀ z a d
variable (k : W ≤ M₀.obj.nonvanishingLocus z)



def affinePoleFrame : LineFrame (M₀.objTensorPow 3).obj W :=
  (poleChartFrame M₀ z 3 (by decide)).restrict (homOfLE k)

def poleField (i : Fin 3) : Γ(Y,W) := (affinePoleFrame M₀ z k).read (v₀ i)

theorem poleField_zero : poleField M₀ z a d k 0 = 1 := by
  unfold poleField affinePoleFrame
  rw [LineFrame.restrict_value,(poleChartValues M₀ z a d).1]
  exact map_one (Y.presheaf.map (homOfLE k).op).hom

theorem openCoeff_restrict {U V : Y.Opens} (i : V ⟶ U) (r : R) :
    Y.presheaf.map i.op (openCoeff π U r) = openCoeff π V r := by
  unfold openCoeff
  simp only [RingHom.comp_apply,← CommRingCat.comp_apply,
    ← Functor.map_comp]
  rfl

theorem PoleRelation.local_raw {δ : Fin 6 → R} (rel : PoleRelation M₀ z a d π δ) :
    raw (openCoeff π W ∘ δ) 1 (poleField M₀ z a d k 1) (poleField M₀ z a d k 2) = 0 := by
  obtain ⟨_,hx,hy⟩ := poleChartValues M₀ z a d
  unfold poleField affinePoleFrame
  rw [LineFrame.restrict_value,LineFrame.restrict_value,hx,hy]
  have h := congrArg (Y.presheaf.map (homOfLE k).op).hom rel
  simp only [map_pow,map_add,map_mul,openCoeff_restrict] at h
  simpa only [MarkedCubic.raw,one_pow,mul_one,Function.comp_apply,sub_eq_zero] using h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
