import EPIPaperIScalarReadByComparison

/-! Two bridge quotients give both prescribed readings once the remaining test line is identified -/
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
    (χ : (pb D.right).obj P ≅ (pb σ).obj O.sheaf)
    (z₀ : (pb D.left).obj P ⟶ 𝟙_ W.Modules)
    {r v' : Bool → K}
local notation "ρ₀" => (χ.hom ≫ asCut σ O)

include g e' h a U in
theorem read_two_bridges [isInvertible X N] [isInvertible Y P] [IsIso z₀]
    (c : (J.comap p).IsEffectiveCartier) (d : (J.comap k).IsEffectiveCartier)
    (time : k.ker.IsEffectiveCartier) (total : (k.ker.comap p).IsEffectiveCartier)
    (prod : k.ker.comap p = J.comap p * O)
    (es : i ≫ k = D.right ≫ p) (el : D.left = m ≫ l)
    (meet : ∀ b, D.first b ≫ m = D.second b ≫ i)
    (π : Y ⟶ Spec (.of (PowerSeries K)))
    (hc : ∀ b, (D.first b ≫ D.left) ≫ π =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
    (ha : ∀ b, r b ≠ 0) (hb : v' false ≠ 0)
    (field : IsField Γ(Z,⊤))
    (iso : Nonempty ((pb D.right).obj ((pb p).obj N ⊗ P) ≅
      (pb D.right).obj (J.comap p).sheaf))
    (test : ∀ y, ∃ (V : Y.Opens) (_ : LineFrame ((pb p).obj N) V)
        (_ : LineFrame (J.comap p).sheaf V) (f : LineFrame P V)
        (t : ⊤ ≤ (D.first y) ⁻¹ᵁ (D.left ⁻¹ᵁ V)) (t' : ⊤ ≤ (D.second y) ⁻¹ᵁ (D.right ⁻¹ᵁ V)),
      observed (D.first y) t z₀ (f.onPreimage D.left).section₀ = 1 ∧
        r y * observed (D.second y) t' ρ₀ (f.onPreimage D.right).section₀ = v' y) :
    D.Read ((pb p).obj N ⊗ P) (J.comap p).sheaf r v' := by
  have : isInvertible Y (J.comap p).sheaf := c.toInvertibleSheaf.property
  obtain ⟨n,w,hf⟩ := two_bridges g J U h a es e' χ c d time total prod
  exact TwoEnds.read_by_comparison el n z₀ ρ₀ w π hc ha hb field iso
    (fun y => hf (D.meet y) (TwoEnds.through_old el y) (meet y)) test

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
