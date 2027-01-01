import EPIPaperIScalarReadOnFibre

/-! A single field point on the total family supplies all three orders on the geometric fibre. The choices of comparison isomorphisms are arbitrary. -/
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
variable (j₀ : (pullback q).obj M₀.obj ≅ M.obj)
    (O : Copies.SpecOf K ⟶ X) (b : O ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    [IsSeparated (X ↘ Spec (.of K))]

local notation "o" => (O ≫ q) (IsLocalRing.closedPoint K)
include j₀ b in
theorem generic_pole_test [Nontrivial Γ(X,q ⁻¹ᵁ M₀.obj.nonvanishingLocus z)]
    (hz : o ∉ M₀.obj.nonvanishingLocus z)
    (ha : o ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus a)
    (hd : o ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus d) :
    Nonempty (PoleTest K K (genericPoleNet q M₀ z a d i) M) := by
  obtain ⟨W,w,e,h,r,s,t,hr,hs,ht,k,l,m⟩ :=
    actual_native_conormal_local_frame_at_field_point (O ≫ q) M₀ z a d hz ha hd
  let p : RationalSection K O.ker := ⟨O,b,rfl⟩
  let y : (O.ker.support : Set X) ⊆ q ⁻¹ᵁ W :=
    p.contains (w := IsLocalRing.closedPoint K) (w (Opens.mem_top _))
  let ρ := p.residue y
  let g := q.app W
  have k' : ρ (g r) = 0 := (read_on_fibre q O b w r).trans k
  have l' : ρ (g s) ≠ 0 := fun u => l ((read_on_fibre q O b w s).symm.trans u)
  have m' : ρ (g t) ≠ 0 := fun u => m ((read_on_fibre q O b w t).symm.trans u)
  obtain ⟨e₀,e₁,e₂,e₃⟩ := localPoleValues M₀ z a d e h r s t hr hs ht
  refine ⟨⟨_,((atCube M₀ e h).onPreimage q).via i,
    ((atGenerator e h).onPreimage q).via j₀,ρ,pullVia q j₀ z,
    nonzero_pullVia q z j₀,?_,?_,?_,g s,l',?_⟩⟩
  · rw [LineFrame.via_preimage_read,e₀]
    exact k'
  · unfold genericPoleNet
    rw [LineFrame.via_preimage_read,e₃]
    exact m'
  · unfold genericPoleNet
    rw [LineFrame.via_preimage_read,LineFrame.via_preimage_read,e₀,e₁,map_pow]
    exact pow_dvd_pow _ (by decide)
  · unfold genericPoleNet
    rw [LineFrame.via_preimage_read,LineFrame.via_preimage_read,e₀,e₂,map_mul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
