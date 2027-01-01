import BiranIIActualOriginalCorollaryThreeTwoSymmetry

namespace BiranII.JointOrdinary.Literal
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.JointGluing BiranII.OriginalProjectiveBaseLineFinite
open BiranII.NativeSelectedMarkedDirectionCorner
open LinearMap Module
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
universe u w

theorem literal_original_corollary_three_two_symmetry
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {Marks : ι → Type u}
    [Finite (Σ i, Marks i)] [DecidableEq (Σ i, Marks i)]
    (p : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ)
    (nV : ι → ℕ) (D₀ : InvertibleSheaf Y)
    {τ : Type w} [DecidableEq τ] (block : ι → τ) :
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : ∀ i, Finite (Marks i) := fun i =>
      Finite.of_injective (fun mm => (⟨i,mm⟩ : Σ j, Marks j)) (by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : ∀ i, Fintype (Marks i) := fun i => Fintype.ofFinite (Marks i)
    let FOwn : ∀ i, Finset (Marks i) := fun i => Finset.univ.filter
      (fun mm => (⟨i,mm⟩ : Σ j, Marks j) ∈ sH)
    let hWeight (i : ι) : Marks i → ℕ := fun mm => nH ⟨i,mm⟩
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let H (J : Finset ι) : ℤ :=
      Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj D₀.obj)
        ((∏ i, (p i).ker ^ (nV i + if i ∈ J then 1 else 0)).comap β).sheaf,⊤)
    let c (i : ι) : ℤ := codim (range (selectedMovedTrace FOwn hWeight P₀ nV i))
    (∀ A B, blockCount block A = blockCount block B → H A = H B) →
      ∃ u : ℤ, maximumAt (corner H c) u ∧
      ∃ J : Finset ι, corner H c J = u ∧
        (∀ i ∈ J, c i ≠ 0) ∧
        (∀ i ∈ J, ∀ j, block i = block j → c i ≤ c j → j ∈ J) ∧
        ((∀ i j, block i = block j → c i = c j) → wholeBlocks block J) :=
  actual_original_corollary_three_two_symmetry π hProj p hbase distinct P₀ hP₀ sH nH nV D₀ block

end
end BiranII.JointOrdinary.Literal
