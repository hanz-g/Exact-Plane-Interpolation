import BiranIIOriginalNativeMarkedTaylorRankOpen
import BiranIIOriginalNativeMarkedTaylorIdealLower
import BiranIINativeWeightedTupleKernelSelectedRoster

/-! The finite selected original mark roster in a single formal field
witness gives a nonempty principal rank-open of the same original
affine chart parameters. On that open, the actual ideal-tensored line
has the upper bound from the witness and the actual lower bound. The
finite basis and its frame coefficients are obtained here, rather
than added as hypotheses. -/
namespace BiranII.NativeSelectedFormalWitnessRankOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualOpenModuleFrame
open BiranII.NativeAffineMarkParameterRing BiranII.NativeWeightedLineKernel
open BiranII.NativeWeightedTupleKernelSelectedRoster
open BiranII.OriginalNativeMarkedTaylorRankOpen BiranII.OriginalNativeMarkedTaylorIdealLower
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_selected_formal_witness_rank_open
    {k F₀ : Type u} [Field k] [Field F₀] [Algebra k F₀]
    {X Y₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y₀.Over (Spec (CommRingCat.of F₀))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g₀ : Y₀ ⟶ X) (H₀ : IsPullback g₀ (Y₀ ↘ Spec (CommRingCat.of F₀)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F₀))))
    (D₀ : X.Modules) (hD₀ : HasNativeCofinalFrames D₀) [Module.Finite k Γ(D₀,⊤)]
    {ι : Type u} (s : Finset ι)
    (A : ι → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (X ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (φ : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i) (hφ : ∀ i, (φ i).toRingHom.Etale)
    (e : ∀ i, SheafOfModules.unit (v i).opensRange.toScheme.ringCatSheaf ≅
      D₀.restrict (v i).opensRange.ι)
    (m₀ : ι → (Spec (CommRingCat.of F₀) ⟶ Y₀)) [∀ i, IsClosedImmersion (m₀ i)]
    (hm₀ : ∀ i, m₀ i ≫ (Y₀ ↘ Spec (CommRingCat.of F₀)) = 𝟙 _)
    (q₀ : ∀ i, A i →ₐ[k] F₀)
    (hMark₀ : ∀ i, m₀ i ≫ g₀ = Spec.map (CommRingCat.ofHom (q₀ i).toRingHom) ≫ v i)
    (w : ι → ℕ) (bnd : ℤ)
    (hBound : (Module.finrank F₀ (LinearMap.ker (nativeGroundWeightedTupleEval F₀
      s (fun i => (m₀ i).ker) w ((Scheme.Modules.pullback g₀).obj D₀))) : ℤ) ≤ bnd) :
    let A' : s → CommAlgCat.{u} k := fun a => A a.val
    let w' : s → ℕ := fun a => w a.val
    ∃ δ : parameterRing A', parameterPoint A' (fun a => q₀ a.val) δ ≠ 0 ∧
      ∀ (F : Type u) [Field F] [Algebra k F] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of F))]
        (g : Y ⟶ X) (_H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
          (Spec.map (CommRingCat.ofHom (algebraMap k F))))
        (m : s → (Spec (CommRingCat.of F) ⟶ Y)) [∀ a, IsClosedImmersion (m a)]
        (_hm : ∀ a, m a ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _)
        (q : ∀ a, A' a →ₐ[k] F)
        (_hMark : ∀ a, m a ≫ g = Spec.map (CommRingCat.ofHom (q a).toRingHom) ≫ v a.val)
        (_hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥Y)
          (((m b).ker).support : Set ↥Y))),
        parameterPoint A' q δ ≠ 0 →
        let Q := (Scheme.Modules.pullback g).obj D₀
        let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset s), ((m a).ker) ^ w' a
        let L := siteTensor Q K.sheaf
        (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd ∧
        max ((Module.finrank k Γ(D₀,⊤) : ℤ) - (jetLength w' : ℤ)) 0 ≤
          (Module.finrank F Γ(L,⊤) : ℤ) ∧
        (Subsingleton (Cohomology D₀ 2) →
          max ((Module.finrank k (Cohomology D₀ 0) : ℤ) -
            (Module.finrank k (Cohomology D₀ 1) : ℤ) +
            (Module.finrank k (Cohomology D₀ 2) : ℤ) - (jetLength w' : ℤ)) 0 ≤
            (Module.finrank F Γ(L,⊤) : ℤ)) := by
  classical
  intro A' w'
  let J : Type u := ULift.{u} (Fin (Module.finrank k Γ(D₀,⊤)))
  let b : Module.Basis J k Γ(D₀,⊤) :=
    (Module.finBasis k Γ(D₀,⊤)).reindex
      (Equiv.ulift.symm : Fin (Module.finrank k Γ(D₀,⊤)) ≃ J)
  let v' (a : s) := v a.val
  let _ : ∀ a : s, IsOpenImmersion (v' a) := fun a => inferInstanceAs (IsOpenImmersion (v a.val))
  let e' (a : s) := e a.val
  let φ' (a : s) : MvPolynomial (Fin 2) k →+* A' a := (φ a.val).toRingHom
  have hCoef (a : s) (j : J) : ∃ c : Γ(X,(v' a).opensRange),
      c • ambientCompatibleFrameSection D₀ (v' a).opensRange (e' a) =
        D₀.presheaf.map (v' a).opensRange.leTop.op (b j) := by
    let U := (v' a).opensRange
    let z := ambientCompatibleFrameSection D₀ U (e' a)
    let t : Γ(D₀,U) := D₀.presheaf.map U.leTop.op (b j)
    obtain ⟨c,hc⟩ := (ambientCompatibleFrameSection_bijective D₀ U (e' a) U le_rfl).surjective t
    have hz : D₀.presheaf.map (homOfLE (le_rfl : U ≤ U)).op z = z := by
      rw [show homOfLE (le_rfl : U ≤ U) = 𝟙 U from Subsingleton.elim _ _,op_id]
      exact ConcreteCategory.congr_hom (D₀.presheaf.map_id (op U)) z
    exact ⟨c,(congrArg (c • ·) hz).symm.trans hc⟩
  choose c hFrame using hCoef
  have hReindex := actual_native_weighted_tuple_kernel_selected_roster F₀ s
    (fun i => (m₀ i).ker) w ((Scheme.Modules.pullback g₀).obj D₀)
  have hNon : 0 ≤ bnd := (Int.natCast_nonneg _).trans hBound
  have hBound' : Module.finrank F₀ (LinearMap.ker (nativeGroundWeightedTupleEval F₀
      (Finset.univ : Finset s) (fun a => (m₀ a.val).ker) w'
      ((Scheme.Modules.pullback g₀).obj D₀))) ≤ bnd.toNat := by
    rw [← hReindex]
    omega
  let m₀' (a : s) := m₀ a.val
  let _ : ∀ a : s, IsClosedImmersion (m₀' a) := fun a => inferInstanceAs (IsClosedImmersion (m₀ a.val))
  obtain ⟨δ,hδ,hR⟩ := actual_original_native_marked_taylor_rank_open
    (g₀ := g₀) (H₀ := H₀) (D₀ := D₀) (hD₀ := hD₀)
    (ι := ↥s) (J := J) (b := b) (A := A') (v := v') (hv := fun a => hv a.val)
    (φ := φ') (hφ := fun a => hφ a.val) (hφK := fun a r => (φ a.val).commutes r)
    (e := e') (c₀ := c) (hFrame := hFrame)
    (m₀ := m₀') (hm₀ := fun a => hm₀ a.val) (q₀ := fun a => q₀ a.val)
    (hMark₀ := fun a => hMark₀ a.val) (w := w') (bd := bnd.toNat) (hBound := hBound')
  refine ⟨δ,hδ,?_⟩
  intro F _ _ Y _ g H m _ hm q hMark hd hq Q K L
  have hR' := hR F g H m hm q hMark hq
  have hL := actual_original_native_marked_taylor_ideal_lower
    (g := g) (H := H) (D₀ := D₀) (hD₀ := hD₀)
    (ι := ↥s) (J := J) (b := b) (A := A') (v := v') (hv := fun a => hv a.val)
    (φ := φ') (hφ := fun a => hφ a.val) (hφK := fun a r => (φ a.val).commutes r)
    (e := e') (c₀ := c) (hFrame := hFrame) (m := m) (hm := hm)
    (q := q) (hMark := hMark) (w := w') (hd := hd)
  refine ⟨?_,hL.2.1,hL.2.2⟩
  rw [hL.1]
  omega

end
end BiranII.NativeSelectedFormalWitnessRankOpen
