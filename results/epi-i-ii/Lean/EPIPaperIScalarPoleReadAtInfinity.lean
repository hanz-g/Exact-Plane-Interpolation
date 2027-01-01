import EPIPaperIScalarCentredPullback
import EPIPaperIScalarGenericPoleTest

/-! The first two entries of the homogeneous pole net vanish at the origin in any frame. -/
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
variable [IsSeparated (X ↘ Spec (.of K))]
local notation "o" => (p.x ≫ q) (IsLocalRing.closedPoint K)
local notation "v₀" => poleNet M₀ z a d



theorem pole_read_infinity {W : Y.Opens}
    (v : (I.support : Set X) ⊆ (q ⁻¹ᵁ W : X.Opens))
    (f : LineFrame (M₀.objTensorPow 3).obj W)
    (hz : o ∉ M₀.obj.nonvanishingLocus z)
    (ha : o ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus a)
    (hd : o ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus d) :
    p.residue v (q.app W (f.read (v₀ 0))) = 0 ∧
    p.residue v (q.app W (f.read (v₀ 1))) = 0 := by
  obtain ⟨V,w,e,h,r,s,t,hr,hs,ht,k,_,_⟩ :=
    actual_native_conormal_local_frame_at_field_point (p.x ≫ q) M₀ z a d hz ha hd
  let y : (I.support : Set X) ⊆ (q ⁻¹ᵁ V : X.Opens) :=
    p.contains (w := IsLocalRing.closedPoint K) (w (Opens.mem_top _))
  have nz : p.residue y (q.app V r) = 0 := by
    change (Scheme.ΓSpecIso (.of K)).hom (atOpen p.x (p.full y) (q.app V r)) = _
    rw [← q.appLE_eq_app (U:=V),at_comp p.x q (p.full y) le_rfl w]
    exact k
  obtain ⟨_,a₀,a₁,_⟩ := localPoleValues M₀ z a d e h r s t hr hs ht
  let H₀ := (InvertibleSheaf.pullback q).obj (M₀.objTensorPow 3)
  obtain ⟨c,_,b⟩ := mark_unit (H:=H₀) p y v ((atCube M₀ e h).onPreimage q) (f.onPreimage q)
  have cmp (u : Γ((M₀.objTensorPow 3).obj,⊤)) :
      p.residue v (q.app W (f.read u)) =
        c * p.residue y (q.app V ((atCube M₀ e h).read u)) := by
    rw [← f.onPreimage_read q,← (atCube M₀ e h).onPreimage_read q]
    exact b _
  rw [cmp,cmp,a₀,a₁,map_pow,map_pow,map_mul,map_mul,nz,zero_pow (by decide : 3 ≠ 0),zero_mul,mul_zero]
  exact ⟨rfl,rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
