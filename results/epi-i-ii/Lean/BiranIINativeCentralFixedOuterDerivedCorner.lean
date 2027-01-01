import BiranIINativeCentralFixedOuterCorner
import BiranIINativeCentralCornerFromSelectedVerticalJets
import BiranIINativeCanonicalGammaJetComparison

/-! Fixed old outer corner with the original actual central native
line and the actual marked selected vertical lines. The native
vertical map kernel is beta and its true signed codimension is
T_i-tri(d_i)+beta_i-gamma_i. gamma is genuine derived H¹ on this
same local line, by the strict official derived comparison. Both
outer/inner actual map identities are supplied by the original
geometry, not merely dimension equality. -/
namespace BiranII.NativeCentralFixedOuterDerivedCorner
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeCentralFixedOuterCorner
open BiranII.NativeCentralCornerFromSelectedVerticalJets BiranII.NativeCentralVerticalJetNumbers
open BiranII.NativeCanonicalBetaUpperReadback BiranII.NativeCanonicalGammaJetComparison
open BiranII.NativeSelectedAttachingDefectComparison BiranII.OriginalSecondSelectedCentralVerticalRestriction
open BiranII.NativeClosedLineDiagram BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativeCentralMultiSeam BiranII.SelectedClosedLineEqualizerCore
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v z w
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

theorem actual_native_central_fixed_outer_derived_corner
    {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    (hEq : SelectedClosedLineEqualizer I J M)
    (B E : ι → Scheme.{u}) (rB : ∀ i, B i ⟶ Spec (CommRingCat.of k))
    (b : ∀ i, B i ⟶ E i) (w : ∀ i, E i ⟶ Proj GP)
    (H D : ∀ i, (B i).IdealSheafData) (L : ∀ i, (B i).Modules)
    {Marks : ι → Type z} (s : ∀ i, Finset (Marks i))
    (coords : ∀ i, Marks i → k × k) (n : ∀ i, Marks i → ℕ)
    (d : ι → ℕ) (P : ι → Prop)
    (hSquare : ∀ i, ActualCentralVerticalRestrictionSquare k rX (rB i) I (J i) (D i) M (L i))
    (hUpper : ∀ i, NativeCanonicalUpperJetSections k (rB i) (L i) (s i) (coords i) (n i) (d i))
    (hDefect : ∀ i, NativeAttachingJetDefectComparison k (rB i) (b i) (w i) (H i) (D i)
      (L i) (s i) (coords i) (n i) (d i) (P i))
    (hGamma : ∀ i, NativeCanonicalGammaJetComparison k (rB i) (L i) (s i) (coords i) (n i) (d i))
    {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (rFixed : ∀ i, V →ₗ[k] Layer k (d i))
    (W : ∀ i, Submodule k (Layer k (d i))) (c : ι → ℕ)
    (hcW : ∀ i, codim (W i) = c i)
    (hBest : bestCorner (outerCount rFixed) (fun i => (c i : ℤ)) Finset.univ ∅
      (finrank k (accepted rFixed W Finset.univ) : ℤ)) :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    ∀ (eV : V ≃ₗ[k] nativeClosedGlobalLine I M)
      (eT : ∀ i, nativeClosedGlobalLine (I ⊔ J i) M ≃ₗ[k] Layer k (d i)),
      (∀ i x, eT i (nativeCentralStrictMap k I J M i (eV x)) = rFixed i x) →
      (∀ i, (range (nativeCentralVerticalMap k I J M i)).map (eT i).toLinearMap = W i) →
      let β (i : ι) := nativeActualSelectedBetaDimension k (rB i) (b i) (w i) (H i) (d i)
      let γ (i : ι) :=
        let _ : (B i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
        finrank k (Cohomology (L i) 1)
      let cTrue (i : ι) : ℤ :=
        (BiranII.jetLength (fun a : s i => n i a.val) : ℤ) - BiranII.tri (d i) + β i - γ i
      (∀ i, finrank k (ker (nativeCentralVerticalMap k I J M i)) = β i ∧ (c i : ℤ) = cTrue i ∧
        β i = finrank k (ker (atSites (fun a : s i => n i a.val) (fun a : s i => coords i a.val) (d i))) ∧
        γ i = finrank k (Targets k (fun a : s i => n i a.val) ⧸
          range (atSites (fun a : s i => n i a.val) (fun a : s i => coords i a.val) (d i+1)))) ∧
      bestCorner (outerCount rFixed) cTrue Finset.univ ∅
        ((finrank k Γ(M,⊤) : ℤ) - ∑ i, (β i : ℤ)) := by
  intro overX eV eT hOuter hRange β γ cTrue
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : Module.Finite k (nativeClosedGlobalLine I M) :=
    Module.Finite.of_injective eV.symm.toLinearMap eV.symm.injective
  have hLocal (i : ι) := actual_native_central_vertical_jet_numbers k rX (rB i)
    (b i) (w i) I (J i) (D i) (H i) M (L i) (s i) (coords i) (n i) (d i) (P i)
      (hSquare i) (hUpper i) (hDefect i)
  let _ : ∀ i, Module.Finite k (nativeClosedGlobalLine (J i) M) := fun i => (hLocal i).1
  let _ : ∀ i, Module.Finite k (nativeClosedGlobalLine (I ⊔ J i) M) := fun i => (hLocal i).2.1
  have hβ (i : ι) : finrank k (ker (nativeCentralVerticalMap k I J M i)) = β i := by
    obtain ⟨_,_,_,_,_,_,h,_⟩ := hLocal i
    exact h
  have hγ (i : ι) : Module.finrank k
      (Targets k (fun a : s i => n i a.val) ⧸
        range (atSites (fun a : s i => n i a.val) (fun a : s i => coords i a.val) (d i+1))) = γ i := by
    let _ : (B i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
    have h := hGamma i
    unfold NativeCanonicalGammaJetComparison at h
    obtain ⟨eGamma⟩ := h
    exact eGamma.finrank_eq.symm
  have hCodim (i : ι) : codim (range (nativeCentralVerticalMap k I J M i)) = c i := by
    calc
      _ = codim ((range (nativeCentralVerticalMap k I J M i)).map (eT i).toLinearMap) := by
        unfold codim
        rw [LinearEquiv.finrank_map_eq, (eT i).finrank_eq]
      _ = codim (W i) := congrArg codim (hRange i)
      _ = c i := hcW i
  have hC (i : ι) : (c i : ℤ) = cTrue i := by
    obtain ⟨_,_,_,_,_,_,_,h⟩ := hLocal i
    have h' : (codim (range (nativeCentralVerticalMap k I J M i)) : ℤ) =
        (jetLength (fun a : s i => n i a.val) : ℤ) - tri (d i) + β i -
          finrank k (Targets k (fun a : s i => n i a.val) ⧸
            range (atSites (fun a : s i => n i a.val) (fun a : s i => coords i a.val) (d i+1))) := h
    rw [hγ i,hCodim i] at h'
    exact h'
  have hLower (i : ι) : β i =
      finrank k (ker (atSites (fun a : s i => n i a.val) (fun a : s i => coords i a.val) (d i))) := by
    obtain ⟨_,_,_,hNeg,hZero,_,_,_⟩ := hLocal i
    by_cases hp : 0 < d i
    · obtain ⟨E⟩ := hNeg hp
      exact (hβ i).symm.trans E.finrank_eq
    · have hz : d i = 0 := Nat.eq_zero_of_not_pos hp
      let _ : Subsingleton (ker (nativeCentralVerticalMap k I J M i)) := hZero hz
      have h₀ : β i = 0 := (hβ i).symm.trans (Module.finrank_eq_zero_of_subsingleton k _)
      have h₁ : finrank k (ker (atSites (fun a : s i => n i a.val)
          (fun a : s i => coords i a.val) (d i))) = 0 := by
        rw [hz]
        let _ : Subsingleton (ker (atSites (fun a : s i => n i a.val)
            (fun a : s i => coords i a.val) 0)) :=
          ⟨fun a b => Subtype.ext (funext fun z => Fin.elim0 z)⟩
        exact Module.finrank_eq_zero_of_subsingleton k _
      exact h₀.trans h₁.symm
  refine ⟨fun i => ⟨hβ i,hC i,hLower i,(hγ i).symm⟩,?_⟩
  have hCorner := actual_native_central_fixed_outer_corner k I J M hEq d eV eT rFixed W hOuter hRange c hBest
  have hc : (fun i => (c i : ℤ)) = cTrue := funext hC
  rw [hc] at hCorner
  simp_rw [hβ] at hCorner
  exact hCorner

end
end BiranII.NativeCentralFixedOuterDerivedCorner
