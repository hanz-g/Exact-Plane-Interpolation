import EPIPaperICommonFibrePrimitiveChain
import EPIPaperICommonInterpolationNormalization

/-! I, §7.5. Test nonvanishing of a line map after any surjective cover and on the two polynomial charts away from the four branches. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! A line map can be tested after restricting to a covering family of schemes. No flatness or reducedness is needed for this implication. -/
open TauCeti.AlgebraicGeometry Presented
variable {B : InvertibleSheaf X} {j : B.obj ⟶ V}

theorem pull_comp_zero {W : X.Modules} (j : W ⟶ V) {Z : Scheme.{u}} (f : Z ⟶ Y) :
    (pullback (f ≫ g)).map j = 0 ↔ (pullback f).map ((pullback g).map j) = 0 := by
  rw [← cancel_epi ((pullbackComp f g).hom.app W),← (pullbackComp f g).hom.naturality,
    Limits.comp_zero,Functor.comp_map]
  conv_rhs => rw [← cancel_mono ((pullbackComp f g).hom.app V),Limits.zero_comp]

theorem nonzero_of_above (y : Y)
    (h : (pullback (Y.fromSpecResidueField y)).map ((pullback g).map j) ≠ 0) :
    (pullback (X.fromSpecResidueField (g y))).map j ≠ 0 := by
  intro u
  apply h
  rw [← pull_comp_zero,← g.SpecMap_residueFieldMap_fromSpecResidueField,pull_comp_zero,
    u,Functor.map_zero]

theorem nonzero_cover (h : Function.Surjective g)
    (t : FibreNonzero (B:=lineOn g B) ((pullback g).map j)) : FibreNonzero (B:=B) j := by
  intro x
  obtain ⟨y,rfl⟩ := h x
  exact nonzero_of_above (B:=B) g y (t y)
end

section
/-! A unimodular pair of coordinates in a single chart rules out a zero restriction along any map meeting the chart. -/
open TauCeti.AlgebraicGeometry Presented
variable {B : InvertibleSheaf X} {j : B.obj ⟶ V}
variable [V.IsQuasicoherent]

set_option maxRecDepth 3800 in
theorem nonzero_pair [Nontrivial Γ(Y,g ⁻¹ᵁ U)] (h : IsAffineOpen U)
    (k : IsAffineOpen (g ⁻¹ᵁ U)) (v : Γ(B.obj,U)) (b : Pair V U)
    {s t : Γ(X,U)} (unit : IsCoprime s t)
    (e : j.app U v = s • b false + t • b true) : (pullback g).map j ≠ 0 := by
  obtain ⟨c,u⟩ := pair_fibre g h k b
  intro z
  have eq := g.pullbackSections_naturality B.obj U j v
  rw [z,e] at eq
  have y : sectionMap g V U (s • b false + t • b true) = 0 := eq.symm
  rw [map_add,map_smulₛₗ,map_smulₛₗ,u,u] at y
  have eq' := congrArg c.repr y
  rw [map_add,c.repr.map_smul,c.repr.map_smul,c.repr_self,c.repr_self,map_zero] at eq'
  have e₀ : (g.app U).hom s = 0 := by
    simpa [Finsupp.single_apply] using DFunLike.congr_fun eq' false
  have e₁ : (g.app U).hom t = 0 := by
    simpa [Finsupp.single_apply] using DFunLike.congr_fun eq' true
  obtain ⟨p,q,r⟩ := unit.map (g.app U).hom
  simp [e₀,e₁] at r

theorem nonzero_at (x : X) (hx : x ∈ U) (h : IsAffineOpen U)
    (v : Γ(B.obj,U)) (b : Pair V U) {s t : Γ(X,U)} (unit : IsCoprime s t)
    (e : j.app U v = s • b false + t • b true) :
    (pullback (X.fromSpecResidueField x)).map j ≠ 0 := by
  let f := X.fromSpecResidueField x
  have r : f ⁻¹ᵁ U = ⊤ := top_unique fun y _ => show f y ∈ U by
    rw [Scheme.fromSpecResidueField_apply]
    exact hx
  have : Nontrivial Γ(Spec (X.residueField x),f ⁻¹ᵁ U) := by rw [r]; infer_instance
  exact nonzero_pair (B:=B) f h (by rw [r]; exact isAffineOpen_top _) v b unit e
end

section
/-! Read off a nonzero map on the closed curve from the two polynomial vectors on any surjective normalization, with separate nonzero vectors at the exceptional fibres. -/
open TauCeti.AlgebraicGeometry Presented
variable {B : InvertibleSheaf X} {j : B.obj ⟶ V}
open Polynomial EPI.FastChain.Interpolation
variable {K : Type u} [Field K] {d e : ℕ} {f p : Polynomial K}

def ReadsAt (j : B.obj ⟶ V) (x : X) (f p : Polynomial K) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
    ∃ (v : Γ(B.obj,U)) (b : Pair V U) (φ : Polynomial K →+* Γ(X,U)),
      j.app U v = φ f • b false + φ p • b true

theorem ReadsAt.nonzero [V.IsQuasicoherent] {x : X} (h : ReadsAt (B:=B) j x f p)
    (c : IsCoprime f p) : (pullback (X.fromSpecResidueField x)).map j ≠ 0 := by
  obtain ⟨_,u,r,v,b,φ,s⟩ := h
  exact nonzero_at (B:=B) x u r v b (c.map φ) s

theorem free_from_columns [V.IsQuasicoherent] (surj : Function.Surjective g)
    (t : Generating d e f p)
    (ends : Fin 4 → Y)
    (branch : ∀ i, (pullback (Y.fromSpecResidueField (ends i))).map ((pullback g).map j) ≠ 0)
    (read : ∀ y : Y, y ∉ Set.range ends →
      ReadsAt (B:=lineOn g B) ((pullback g).map j) y f p ∨
      ReadsAt (B:=lineOn g B) ((pullback g).map j) y (reflect d f) (reflect e p)) :
    FibreNonzero (B:=B) j := by
  apply nonzero_cover (B:=B) g surj
  intro y
  by_cases n : y ∈ Set.range ends
  · obtain ⟨i,rfl⟩ := n
    exact branch i
  rcases read y n with h|h
  · exact h.nonzero t.affine
  · exact h.nonzero t.infinity
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
