import BiranIINativeOfficialOrdinaryMarkedSignedSections

/-! Exact signed transfer of the already established moving rank on a
single ACTUAL Option-marked second blowup. Only the moving none order
is nonnegative and variable. Every other fixed mark may have order -1.
The first bundle is fixed, and every signed representative of each
original class is compared to the same clamped Γ space. No new rank
or motion calculation occurs. -/
namespace BiranII.NativeSignedMovingMarkedLineRank
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u z
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ρ : Type z} [Fintype ρ] (q : Option ρ → (Spec (CommRingCat.of k) ⟶ Y))
variable (hq : ∀ b, q b ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hq

theorem actual_native_signed_moving_marked_line_rank
    (distinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (nH : ρ → ℤ) (hnH : ∀ b, -1 ≤ nH b) :
    let I : Y.IdealSheafData := ⨅ b, (q b).ker
    let X := I.blowup
    let β := I.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let W (r : ℕ) : Option ρ → ℤ := fun b => b.elim (r : ℤ) nH
    let W₀ (r : ℕ) : Option ρ → ℕ := fun b => b.elim r (fun j => (nH j).toNat)
    let K (r : ℕ) : Y.IdealSheafData := ∏ b, (q b).ker ^ W₀ r b
    let L₀ (r : ℕ) := siteTensor ((Scheme.Modules.pullback β).obj Q) ((K r).comap β).sheaf
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∀ n : ℕ,
      (∀ r : ℕ, Module.Finite k Γ(L₀ r,⊤)) →
      (2 * Module.finrank k Γ(L₀ (n+1),⊤) ≤
        Module.finrank k Γ(L₀ n,⊤) + Module.finrank k Γ(L₀ (n+2),⊤) + 1) →
      ∃ (hCart : ∀ b, ((q b).ker.comap β).IsEffectiveCartier)
        (M : ℕ → InvertibleSheaf X),
        let c (r : ℕ) := LineBundleClass.pullback β (mk QB) *
          (∏ b, mk (hCart b).toInvertibleSheaf ^ W r b)
        (∀ r, mk (M r) = c r) ∧
        (∀ r, HasNativeCofinalFrames (M r).obj) ∧
        (∀ r, Module.Finite k Γ((M r).obj,⊤)) ∧
        (2 * Module.finrank k Γ((M (n+1)).obj,⊤) ≤
          Module.finrank k Γ((M n).obj,⊤) + Module.finrank k Γ((M (n+2)).obj,⊤) + 1) ∧
        ∀ (r : ℕ) (N : InvertibleSheaf X), mk N = c r →
          Nonempty (Γ(N.obj,⊤) ≃ₗ[k] Γ((M r).obj,⊤)) := by
  classical
  intro I X β QB W W₀ K L₀ overX n hFinite hRank
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let E (b : Option ρ) := (q b).ker.comap β
  have hw (r : ℕ) (b : Option ρ) : -1 ≤ W r b := by
    cases b with
    | none => change -1 ≤ (r : ℤ); omega
    | some j => exact hnH j
  have hW (r : ℕ) : (fun b => (W r b).toNat) = W₀ r := by
    funext b
    cases b <;> rfl
  have hSigned (r : ℕ) :
      ∃ hCart : ∀ b, (E b).IsEffectiveCartier,
        let c := LineBundleClass.pullback β (mk QB) *
          (∏ b, mk (hCart b).toInvertibleSheaf ^ W r b)
        (∃ M : InvertibleSheaf X, mk M = c ∧ HasNativeCofinalFrames M.obj) ∧
        ∀ N : InvertibleSheaf X, mk N = c → Nonempty (Γ(N.obj,⊤) ≃ₗ[k] Γ(L₀ r,⊤)) := by
    obtain ⟨hCart,hRep,hComp⟩ :=
      actual_native_official_ordinary_marked_signed_sections π q hq distinct Q hQ (W r) (hw r)
    refine ⟨hCart,hRep,?_⟩
    intro N hN
    obtain ⟨e⟩ := hComp N hN
    let LRaw := siteTensor ((Scheme.Modules.pullback β).obj Q)
      ((∏ b, (q b).ker ^ (W r b).toNat).comap β).sheaf
    have hK : (∏ b, (q b).ker ^ (W r b).toNat) = K r :=
      Finset.prod_congr rfl (fun b _ => congrArg (fun s : ℕ => (q b).ker ^ s)
        (congrFun (hW r) b))
    have hL : LRaw = L₀ r := congrArg (fun J : Y.IdealSheafData =>
      siteTensor ((Scheme.Modules.pullback β).obj Q) (J.comap β).sheaf) hK
    have hRaw : Nonempty (Γ(N.obj,⊤) ≃ₗ[k] Γ(LRaw,⊤)) := ⟨e⟩
    exact hL ▸ hRaw
  obtain ⟨hCart,_hRep,_hComp⟩ := hSigned 0
  let c (r : ℕ) := LineBundleClass.pullback β (mk QB) *
    (∏ b, mk (hCart b).toInvertibleSheaf ^ W r b)
  have allRep (r : ℕ) : ∃ M : InvertibleSheaf X, mk M = c r ∧
      HasNativeCofinalFrames M.obj ∧
      ∀ N : InvertibleSheaf X, mk N = c r → Nonempty (Γ(N.obj,⊤) ≃ₗ[k] Γ(L₀ r,⊤)) := by
    obtain ⟨hCart',hRep,hComp⟩ := hSigned r
    have hC : hCart' = hCart := Subsingleton.elim _ _
    subst hCart'
    obtain ⟨M,hM,hFr⟩ := hRep
    exact ⟨M,hM,hFr,hComp⟩
  choose M hM hFr hComp using allRep
  let e (r : ℕ) := Classical.choice (hComp r (M r) (hM r))
  have hFin (r : ℕ) : Module.Finite k Γ((M r).obj,⊤) := by
    let _ : Module.Finite k Γ(L₀ r,⊤) := hFinite r
    exact Module.Finite.equiv (e r).symm
  have hR : 2 * Module.finrank k Γ((M (n+1)).obj,⊤) ≤
      Module.finrank k Γ((M n).obj,⊤) + Module.finrank k Γ((M (n+2)).obj,⊤) + 1 := by
    rw [(e (n+1)).finrank_eq,(e n).finrank_eq,(e (n+2)).finrank_eq]
    exact hRank
  refine ⟨hCart,M,hM,hFr,hFin,hR,?_⟩
  intro r N hN
  obtain ⟨eN⟩ := hComp r N hN
  exact ⟨eN.trans (e r).symm⟩

end
end BiranII.NativeSignedMovingMarkedLineRank
