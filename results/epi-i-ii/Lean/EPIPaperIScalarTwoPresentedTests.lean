import EPIPaperIScalarSharedOutsideFrames

/-! Binary presentations alone produce the shared tests on both components -/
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

variable {W : Scheme.{u}}
open BridgeComparison
variable {w : SpecOf K ⟶ X}
open MonoidalCategory

variable {T : Z.Modules} {u v : T ⟶ 𝟙_ Z.Modules}
    {I I' : X.IdealSheafData} {σ : Z ⟶ X}
    (pi : Presents D.right I u) (po : Presents σ I' v)
    (c : I.IsEffectiveCartier) (d : I.comap D.left = ⊤)

include c d in
theorem unit_of_miss : IsIso (asCut D.left I) := by
  obtain ⟨e,h⟩ := Presents.miss c d
  rw [← h,Category.comp_id]
  infer_instance

include d in
theorem two_tests (M N : X.Modules) [isInvertible X M] [isInvertible X N]
    (pair : ∀ y, ∃ (S : Z.Opens) (k : ⊤ ≤ (D.second y) ⁻¹ᵁ S) (s : Γ(T,S)),
      observed (D.second y) k u s = a y ∧ observed (D.second y) k v s = b y)
    (ha : ∀ y, a y ≠ 0) (hb : ∀ y, b y ≠ 0) (y : Bool) :
    ∃ (V : X.Opens) (_ : LineFrame M V) (_ : LineFrame N V) (f : LineFrame I.sheaf V)
        (t : ⊤ ≤ (D.first y) ⁻¹ᵁ (D.left ⁻¹ᵁ V)) (t' : ⊤ ≤ (D.second y) ⁻¹ᵁ (D.right ⁻¹ᵁ V)),
      observed (D.first y) t (asCut D.left I) (f.onPreimage D.left).section₀ = 1 ∧
        (b y)⁻¹ * observed (D.second y) t' ((reference pi po).hom ≫ asCut σ I')
          (f.onPreimage D.right).section₀ = (a y)⁻¹ := by
  obtain ⟨V,h,⟨m⟩,⟨n⟩,t,t'⟩ := shared_outside M N d y
  refine ⟨V,m,n,outside_ideal h,t,t',?_,?_⟩
  · exact cut_one (Iso.refl _) (Category.id_comp (asCut D.left I)) t h
  obtain ⟨S,k,s,ha',hb'⟩ := pair y
  rw [reference_div pi po t' h k s (ha'.symm ▸ ha y),ha',hb',div_eq_mul_inv,
    ← mul_assoc,inv_mul_cancel₀ (hb y),one_mul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
