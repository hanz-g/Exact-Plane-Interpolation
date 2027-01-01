import EPIEllipticTateLineFiniteComparison
import EPIPaperIScalarFibreMap

/-! Read a global section on a single framing open containing the support. Vanishing of its scalar there kills its restriction to the whole closed subscheme. -/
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


theorem restrict_zero [QuasiSeparatedSpace X] (I : X.IdealSheafData)
    (p : (I.support : Set X) ⊆ U) (a : IsAffineOpen U) (b : LineFrame T U)
    (x : Γ(T,⊤)) (z : b.read x ∈ I.ideal ⟨U,a⟩) :
    I.subschemeι.pullbackSections T ⊤ x = 0 := by
  let g := I.subschemeι
  let N := (pullback g).obj T
  let j := (Opens.map g.base).map U.leTop
  have h : g ⁻¹ᵁ (⊤ : X.Opens) ≤ g ⁻¹ᵁ U :=
    fun y _ => p (I.range_subschemeι.le (Set.mem_range_self y))
  have : IsIso j := ⟨homOfLE h,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  let f : T ⟶ (pushforward g).obj N := (pullbackPushforwardAdjunction g).unit.app T
  change f.app ⊤ x = 0
  have h₀ : Function.Injective (((pushforward g).obj N).presheaf.map U.leTop.op) :=
    (ConcreteCategory.bijective_of_isIso (N.presheaf.map j.op)).1
  apply h₀
  have m : T.presheaf.map U.leTop.op x = b.read x • b.section₀ :=
    (b.synthesis.apply_symm_apply _).symm
  rw [← Hom.naturality_apply,m,map_zero]
  exact pull_ideal_zero I a _ _ z

theorem restrict_power_zero [QuasiSeparatedSpace X] (I : X.IdealSheafData)
    (p : (I.support : Set X) ⊆ U) (a : IsAffineOpen U) (b : LineFrame T U)
    (x : Γ(T,⊤)) (z : b.read x ∈ I.ideal ⟨U,a⟩ ^ r) :
    (I^r).subschemeι.pullbackSections T ⊤ x = 0 := by
  apply restrict_zero _ _ a b
  · rwa [ideal_pow]
  cases r <;> simp [p]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
