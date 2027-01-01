import EPIPaperICommonApplicationFiniteNine
import EPIPaperICommonUniformChart

/-! Choose all three line frames on the same simple affine disc. The pointed arc can be fixed before any choice of frames. -/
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


variable {Y : Scheme.{u}} {J : Y.IdealSheafData}

theorem choose_atlas [IsSeparated (X ↘ Spec (.of K))]
    (P M L : InvertibleSheaf X) (g : X ⟶ Y)
    (b : J.IsEffectiveCartier) (m : Branch.RationalSection K (J.comap g))
    (t : Branch.AtTrace (K:=K) (J.comap g) K) (k : t.HasParameter) :
    ∃ c : LineAtlas K (J.comap g) P M L, c.t = t ∧ c.Simple := by
  obtain ⟨W,h₀,x,kx⟩ := k
  let z := t.g (IsLocalRing.closedPoint (PowerSeries K))
  obtain ⟨U,h,y,_,e⟩ := b (g z)
  obtain ⟨A,a,⟨p⟩⟩ := line_around P z
  obtain ⟨B,j,⟨d⟩⟩ := line_around M z
  obtain ⟨O,o,v,r,⟨l⟩⟩ := line_affine L
    (show z ∈ (A ⊓ B) ⊓ (W ⊓ g ⁻¹ᵁ U.val) from ⟨⟨a,j⟩,h₀,h⟩)
  have h₁ : O ≤ A ⊓ B := r.trans inf_le_left
  have h₂ : O ≤ W ⊓ g ⁻¹ᵁ U.val := r.trans inf_le_right
  let c : LineAtlas K (J.comap g) P M L := ⟨t,O,o,v,
    p.restrict (homOfLE (h₁.trans inf_le_left)),d.restrict (homOfLE (h₁.trans inf_le_right)),l⟩
  have s := t.support m (U:=O) v
  have w : O ≤ g ⁻¹ᵁ U.val := h₂.trans inf_le_right
  refine ⟨c,rfl,s,?_,X.presheaf.map (homOfLE (h₂.trans inf_le_left)).op x,
    (t.shrink v (h₂.trans inf_le_left) h₀ x).trans kx⟩
  change SimpleIdeal K ((J.comap g).ideal ⟨O,o⟩)
  refine ⟨m.residue s,(g.appLE U O w).hom y,m.kernel s o,?_⟩
  rw [ideal_comap_of_le J g U ⟨O,o⟩ w,e,Ideal.map_span,Set.image_singleton]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
