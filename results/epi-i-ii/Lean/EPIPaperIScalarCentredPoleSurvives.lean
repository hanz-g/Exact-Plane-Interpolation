import EPIPaperIScalarPoleTermSeparates

/-! Nonvanishing of the first centred cubic as an entire section. This only uses a nonzero linear pole and a generator at its zero. -/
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



theorem centred_first_nonzero [IsIntegral X]
    (j : (pullback q).obj (M₀.objTensorPow 3).obj ≅ T)
    (hz : o ∉ M₀.obj.nonvanishingLocus z)
    (ha : o ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus a)
    (hd : o ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus d)
    (nz : q.pullbackSections M₀.obj ⊤ z ≠ 0) (b : Γ(Y,⊤)) :
    pullVia q j (v₀ 1 - b • v₀ 0) ≠ 0 := by
  obtain ⟨V,w,e,h,r,s,t,hr,hs,ht,k,l,_⟩ :=
    actual_native_conormal_local_frame_at_field_point (p.x ≫ q) M₀ z a d hz ha hd
  let y : (I.support : Set X) ⊆ (q ⁻¹ᵁ V : X.Opens) :=
    p.contains (w := IsLocalRing.closedPoint K) (w (Opens.mem_top _))
  have val (u : Γ(Y,V)) :
      p.residue y (q.app V u) = evalTrait (p.x ≫ q) w u := by
    change (Scheme.ΓSpecIso (.of K)).hom (atOpen p.x (p.full y) (q.app V u)) = _
    rw [← q.appLE_eq_app (U:=V),at_comp p.x q (p.full y) le_rfl w]
    rfl
  obtain ⟨r₀,a₀,a₁,_⟩ := localPoleValues M₀ z a d e h r s t hr hs ht
  have ne := pole_cancellation q M₀ z p V e h r s r₀ nz y
    ((val r).trans k) (by rw [val];exact l) (Y.presheaf.map V.leTop.op b)
  intro n
  apply ne
  let f := atCube M₀ e h
  have mapMinus (u v : Γ((M₀.objTensorPow 3).obj,⊤)) :
      f.read (u-v) = f.read u - f.read v := by
    unfold LineFrame.read
    rw [_root_.map_sub (((M₀.objTensorPow 3).obj.presheaf.map V.leTop.op).hom),_root_.map_sub]
  have nr := LineFrame.via_preimage_read q f j (v₀ 1 - b • v₀ 0)
  rw [n,LineFrame.read_zero_global,mapMinus,LineFrame.read_smul] at nr
  unfold f at nr
  rw [a₀,a₁] at nr
  exact nr.symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
