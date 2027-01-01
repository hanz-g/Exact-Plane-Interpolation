import EPIPaperIScalarActualBaseScalars

/-! Use the same unscaled affine relation on a section and on the whole generic open. -/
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
variable (π : Y ⟶ Spec (.of R)) {W : Y.Opens}
variable (δ : Fin 6 → R)

def PoleRelation : Prop :=
  let x := native_conormal_power_ratio M₀ z 2 (by decide) a
  let y := native_conormal_power_ratio M₀ z 3 (by decide) d
  let φ := openCoeff π U₀
  y^2 = φ (δ 0) + φ (δ 1)*x + φ (δ 2)*y + φ (δ 3)*x^2 +
    φ (δ 4)*(x*y) + φ (δ 5)*x^3

variable {M₀ z a d π δ}

theorem PoleRelation.at_section (l : PoleRelation M₀ z a d π δ)
    (k : Q ≫ π = 𝟙 _) (w : ⊤ ≤ Q ⁻¹ᵁ U₀) :
    let v := traitMark M₀ z a d Q w
    raw δ 1 v.1 v.2 = 0 := by
  dsimp only [PoleRelation] at l
  have h := congrArg (evalTrait Q w) l
  simp only [map_add,map_mul,map_pow,section_coeff Q π k w] at h
  exact from_affine _ _ _ _ h (mul_one _).symm (mul_one _).symm

theorem PoleRelation.on_fibre (l : PoleRelation M₀ z a d π δ)
    (k : q ≫ π = (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom β)) :
    (genericPoleFrame q M₀ z i).Cubic (genericPoleNet q M₀ z a d i) (β ∘ δ) :=
  genericPoleCubic q M₀ z a d i δ (openCoeff π U₀) β (fibre_coeff q β π k U₀) l

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
