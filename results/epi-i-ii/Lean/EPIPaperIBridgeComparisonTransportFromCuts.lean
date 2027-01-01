import EPIPaperIBridgeComparisonFromTwoCuts

/-! Read the node character using only a vanishing Picard class on the normalized bridge -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y Z S C B : Scheme.{u}} {p : Y ⟶ X} {s : Z ⟶ Y} {b : Z ⟶ X}
    {v : B ⟶ X} {w : B ⟶ Y} {t : B ⟶ Z} {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback
variable {A : Y.Modules} (F : (pb p).obj M ⟶ A)
variable {k : S ⟶ X} {i : Z ⟶ S} {l : S ⟶ Y}
    {d : B ⟶ S} (g : k = l ≫ p)
    {σ : Z ⟶ Y}
open CategoryTheory.Limits MonoidalCategory
variable (J : X.IdealSheafData)
open TauCeti.AlgebraicGeometry LineBundleClass
variable (L : InvertibleSheaf X) (U : (J.comap k).sheaf ≅ (pb k).obj L.obj)
variable [IsClosedImmersion k]
    (h : k.ker ≤ J) (a : 𝟙_ X.Modules ≅ k.ker.sheaf)
    (e : i ≫ k = s ≫ p) (e' : i ≫ k = σ ≫ p)
open Functor.LaxMonoidal
open BinaryFrame
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {K : Type u} [Field K] {W : Scheme.{u}} {O : Y.IdealSheafData}
    {D : TwoEnds K Y W Z} {m : W ⟶ S} {P : Y.Modules}
    {I : Y.IdealSheafData} {T : Z.Modules} {u v : T ⟶ 𝟙_ Z.Modules}
    {r₀ r₁ : Bool → K}
include g e' h a U in
theorem transport_from_cuts
    (c : (J.comap p).IsEffectiveCartier) (d : (J.comap k).IsEffectiveCartier)
    (time : k.ker.IsEffectiveCartier) (total : (k.ker.comap p).IsEffectiveCartier)
    (prod : k.ker.comap p = J.comap p * O)
    (es : i ≫ k = D.right ≫ p) (el : D.left = m ≫ l)
    (meet : ∀ b, D.first b ≫ m = D.second b ≫ i)
    (π : Y ⟶ Spec (.of (PowerSeries K)))
    (hc : ∀ b, (D.first b ≫ D.left) ≫ π =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
    (field : IsField Γ(Z,⊤))
    (hi : I.IsEffectiveCartier)
    (z : LineBundleClass.pullback D.right ((LineBundleClass.pullback p (LineBundleClass.mk L) * LineBundleClass.mk hi.toInvertibleSheaf) /
      LineBundleClass.mk c.toInvertibleSheaf) = 1)
    (miss : I.comap D.left = ⊤)
    (pi : Presents D.right I u) (po : Presents σ O v)
    (pair : ∀ y, ∃ (S : Z.Opens) (k : ⊤ ≤ (D.second y) ⁻¹ᵁ S) (s : Γ(T,S)),
      observed (D.second y) k u s = r₀ y ∧ observed (D.second y) k v s = r₁ y)
    (ha : ∀ b, r₀ b ≠ 0) (hb : ∀ b, r₁ b ≠ 0) :
    D.Transport ((LineBundleClass.pullback p (LineBundleClass.mk L) * LineBundleClass.mk hi.toInvertibleSheaf) /
      LineBundleClass.mk c.toInvertibleSheaf) r₁⁻¹ r₀⁻¹ := by
  let F := (InvertibleSheaf.pullback p).obj L
  have : isInvertible Y I.sheaf := hi.toInvertibleSheaf.property
  let Q : InvertibleSheaf Y := ⟨F.obj ⊗ I.sheaf, inferInstance⟩
  have he : LineBundleClass.mk (F.tensorProduct hi.toInvertibleSheaf) =
      LineBundleClass.mk Q := mk_eq_mk_iff.mpr ⟨F.tensorProductObjIso hi.toInvertibleSheaf⟩
  rw [LineBundleClass.pullback_mk, ← mk_tensorProduct,he] at z ⊢
  rw [LineBundleClass.pullback_div,LineBundleClass.pullback_mk,LineBundleClass.pullback_mk] at z
  have iso := mk_eq_mk_iff.mp (div_eq_one.mp z)
  refine ⟨_,_,rfl,?_⟩
  exact read_from_cuts (I:=I) g J U h a e' c d time total prod es el meet π hc field iso
    hi miss pi po pair ha hb

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
