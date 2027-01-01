import EPIPaperIScalarConstantOverClosed

/-! Two linear forms on a line have the same cross products on sections over any two neighborhoods of the point. -/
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

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}

open EPI.Elliptic.MarkedCubic
variable {T : Y.Modules} {S S' : Y.Opens}
    {u : T ⟶ 𝟙_ Y.Modules} {v : T ⟶ 𝟙_ Y.Modules}
    {L : LineFrame T S}


def observed (p : SpecOf K ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ S) (u : T ⟶ 𝟙_ Y.Modules)
    (s : Γ(T,S)) : K := evalTrait p h (u.app S s)

theorem observed.restrict (h : ⊤ ≤ p ⁻¹ᵁ S) (k : ⊤ ≤ p ⁻¹ᵁ S')
    (e : S' ⟶ S) (u : T ⟶ 𝟙_ Y.Modules) (s : Γ(T,S)) :
    observed p k u (T.presheaf.map e.op s) = observed p h u s := by
  unfold observed
  rw [Hom.naturality_apply]
  exact trait_restrict p h k e _

theorem observed.smul (h : ⊤ ≤ p ⁻¹ᵁ S) (u : T ⟶ 𝟙_ Y.Modules)
    (s : Γ(T,S)) (a : Γ(Y,S)) :
    observed p h u (a • s) = evalTrait p h a * observed p h u s := by
  unfold observed
  rw [u.app_smul]
  exact map_mul _ _ _

theorem observed.cross (h : ⊤ ≤ p ⁻¹ᵁ S) (k : ⊤ ≤ p ⁻¹ᵁ S')
    (u v : T ⟶ 𝟙_ Y.Modules) (L : LineFrame T S) (t : Γ(T,S')) :
    observed p h v L.section₀ * observed p k u t =
      observed p h u L.section₀ * observed p k v t := by
  let i : S ⊓ S' ⟶ S := homOfLE inf_le_left
  let j : S ⊓ S' ⟶ S' := homOfLE inf_le_right
  have w : ⊤ ≤ p ⁻¹ᵁ (S ⊓ S') := by rw [Scheme.Hom.preimage_inf]; exact le_inf h k
  obtain ⟨z,e⟩ := (L.frame _ i).2 (T.presheaf.map j.op t)
  rw [← observed.restrict h w i,← observed.restrict k w j,
      ← observed.restrict h w i u,← observed.restrict k w j v,← e,observed.smul,observed.smul]
  ac_rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
