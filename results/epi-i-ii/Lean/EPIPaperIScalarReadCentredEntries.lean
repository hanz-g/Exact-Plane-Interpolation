import EPIPaperIScalarRelativeAffineCoordinates

/-! Subtracting a base coordinate commutes with reading a section in the affine pole frame. -/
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



theorem read_centre (q₀ : Y ⟶ Spec (.of (PowerSeries K))) (i : Fin 3) (r : PowerSeries K) :
    (affinePoleFrame M₀ z k).read (centreSection q₀ v₀ i r) =
      poleField M₀ z a d k i - openCoeff q₀ W r := by
  let f := affinePoleFrame M₀ z k
  have sub (s t : Γ((M₀.objTensorPow 3).obj,⊤)) :
      f.read (s-t) = f.read s - f.read t := by
    unfold LineFrame.read
    rw [_root_.map_sub (((M₀.objTensorPow 3).obj.presheaf.map W.leTop.op).hom),_root_.map_sub]
  have h : f.read (v₀ 0) = 1 := poleField_zero M₀ z a d k
  unfold centreSection
  rw [sub,LineFrame.read_smul,h,mul_one]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
