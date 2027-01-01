import EPIPaperIScalarTwoPresentedTests

/-! Reduction of the two-bridge comparison to two ordinary homogeneous presentations -/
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
    (U : (J.comap k).sheaf ≅ (pb k).obj N)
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
theorem read_from_cuts [isInvertible X N]
    (c : (J.comap p).IsEffectiveCartier) (d : (J.comap k).IsEffectiveCartier)
    (time : k.ker.IsEffectiveCartier) (total : (k.ker.comap p).IsEffectiveCartier)
    (prod : k.ker.comap p = J.comap p * O)
    (es : i ≫ k = D.right ≫ p) (el : D.left = m ≫ l)
    (meet : ∀ b, D.first b ≫ m = D.second b ≫ i)
    (π : Y ⟶ Spec (.of (PowerSeries K)))
    (hc : ∀ b, (D.first b ≫ D.left) ≫ π =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
    (field : IsField Γ(Z,⊤))
    (iso : Nonempty ((pb D.right).obj ((pb p).obj N ⊗ I.sheaf) ≅
      (pb D.right).obj (J.comap p).sheaf))
    (hi : I.IsEffectiveCartier) (miss : I.comap D.left = ⊤)
    (pi : Presents D.right I u) (po : Presents σ O v)
    (pair : ∀ y, ∃ (S : Z.Opens) (k : ⊤ ≤ (D.second y) ⁻¹ᵁ S) (s : Γ(T,S)),
      observed (D.second y) k u s = r₀ y ∧ observed (D.second y) k v s = r₁ y)
    (ha : ∀ b, r₀ b ≠ 0) (hb : ∀ b, r₁ b ≠ 0) :
    D.Read ((pb p).obj N ⊗ I.sheaf) (J.comap p).sheaf r₁⁻¹ r₀⁻¹ := by
  have := unit_of_miss hi miss
  have : isInvertible Y (J.comap p).sheaf := c.toInvertibleSheaf.property
  have : isInvertible Y I.sheaf := hi.toInvertibleSheaf.property
  exact read_two_bridges g J U h a e' (reference pi po) (asCut D.left I)
    c d time total prod es el meet π hc (fun b => inv_ne_zero (hb b))
    (inv_ne_zero (ha false)) field iso (two_tests pi po miss _ _ pair ha hb)

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
