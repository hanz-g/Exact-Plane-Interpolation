import BiranIINativeCentralVerticalJetNumbers
import BiranIINativeCanonicalBetaUpperReadback

/-! Central-fibre lower bound using closed adjunction and the selected blowups. Here β is the
signed lower section dimension and δ is the ordered jet cokernel. H⁰ finiteness on the strict
component is a hypothesis. Vertical and seam finiteness follow in the proof. -/
namespace BiranII.NativeCentralCornerFromSelectedVerticalJets
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeCentralMultiSeam
open BiranII.NativeCentralVerticalJetNumbers
open BiranII.NativeSelectedAttachingRestrictionKernel BiranII.NativeSelectedAttachingDefectComparison
open BiranII.NativeCanonicalBetaUpperReadback BiranII.OriginalSecondSelectedCentralVerticalRestriction
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v w
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
def nativeActualSelectedBetaDimension
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (H : B.IdealSheafData) (d : ℕ) : ℕ :=
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Module.finrank k Γ(sameNativeWeightedDegree k b w H ((d : ℤ)-1),⊤)

theorem actual_native_central_corner_from_selected_vertical_jets
    {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type v} [DecidableEq ι] [Fintype ι]
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    (hEq : BiranII.SelectedClosedLineEqualizerCore.SelectedClosedLineEqualizer I J M)
    (hStrictFinite : let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
      Module.Finite k (nativeClosedGlobalLine I M))
    (B E : ι → Scheme.{u}) (rB : ∀ i, B i ⟶ Spec (CommRingCat.of k))
    (b : ∀ i, B i ⟶ E i) (w : ∀ i, E i ⟶ Proj GP)
    (H D : ∀ i, (B i).IdealSheafData) (L : ∀ i, (B i).Modules)
    {Marks : ι → Type w} (s : ∀ i, Finset (Marks i))
    (coords : ∀ i, Marks i → k × k) (n : ∀ i, Marks i → ℕ)
    (d : ι → ℕ) (P : ι → Prop)
    (hSquare : ∀ i, ActualCentralVerticalRestrictionSquare k rX (rB i) I (J i) (D i) M (L i))
    (hUpper : ∀ i, NativeCanonicalUpperJetSections k (rB i) (L i) (s i) (coords i) (n i) (d i))
    (hDefect : ∀ i, NativeAttachingJetDefectComparison k (rB i) (b i) (w i) (H i) (D i)
      (L i) (s i) (coords i) (n i) (d i) (P i)) (T : Finset ι) :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    let β (i : ι) := nativeActualSelectedBetaDimension k (rB i) (b i) (w i) (H i) (d i)
    let δ (i : ι) := Module.finrank k
      (BiranII.Targets k (fun a : s i => n i a.val) ⧸
        LinearMap.range (BiranII.atSites (fun a : s i => n i a.val)
          (fun a : s i => coords i a.val) (d i+1)))
    (∑ i, (β i : ℤ)) +
      BiranII.outerCount (nativeCentralStrictMap k I J M) T -
      ∑ i ∈ Finset.univ \ T,
        ((BiranII.jetLength (fun a : s i => n i a.val) : ℤ) - BiranII.tri (d i) + β i - δ i)
      ≤ (Module.finrank k Γ(M,⊤) : ℤ) := by
  intro overX β δ
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : Module.Finite k (nativeClosedGlobalLine I M) := hStrictFinite
  have hLocal (i : ι) := actual_native_central_vertical_jet_numbers k rX (rB i)
    (b i) (w i) I (J i) (D i) (H i) M (L i) (s i) (coords i) (n i) (d i) (P i)
      (hSquare i) (hUpper i) (hDefect i)
  let _ : ∀ i, Module.Finite k (nativeClosedGlobalLine (J i) M) := fun i => (hLocal i).1
  let _ : ∀ i, Module.Finite k (nativeClosedGlobalLine (I ⊔ J i) M) := fun i => (hLocal i).2.1
  have hβ (i : ι) : Module.finrank k (LinearMap.ker (nativeCentralVerticalMap k I J M i)) = β i := by
    obtain ⟨_,_,_,_,_,_,h,h'⟩ := hLocal i
    exact h
  have hC (i : ι) : (BiranII.codim (LinearMap.range (nativeCentralVerticalMap k I J M i)) : ℤ) =
      (BiranII.jetLength (fun a : s i => n i a.val) : ℤ) - BiranII.tri (d i) + β i - δ i := by
    obtain ⟨_,_,_,_,_,_,h,h'⟩ := hLocal i
    exact h'
  have hBound := actual_native_central_sections_corner_lower k I J M hEq T
  simp_rw [hβ,hC] at hBound
  exact hBound

end
end BiranII.NativeCentralCornerFromSelectedVerticalJets
