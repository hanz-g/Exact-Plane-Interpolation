import EPINativeSectionNaturality
import BiranIINativeFramedFractionSections
import BiranIIAffinePrincipalPartition

/-! Contract actual native kernel cochains on a finite principal cover of
one integral affine arm, in the same frame and actual common fraction
field. The answer consists of sections of the original module. -/
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.AffinePrincipalPartition BiranII.AffinePrincipalFractionClear
open BiranII.NativeFramedFractionSections BiranII.NativeAffinePrincipalFraction
open BiranII.NativeSubopenFrameCoefficient
open scoped AlgebraicGeometry

namespace BiranII.NativeAffineFramedCocycleContraction
universe u v
set_option autoImplicit false
noncomputable section
variable {X : Scheme.{u}} {M : X.Modules}

theorem actual_native_affine_framed_cocycle_contraction
    (U : X.Opens) [IsDomain Γ(X,U)] (hU : IsAffineOpen U)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    {ι : Type v} [Fintype ι] (a : ι → Γ(X,U)) (ha : ∀ i, a i ≠ 0)
    (hspan : Ideal.span (Set.range a) = ⊤) :
    let V : ι → X.Opens := fun i => X.basicOpen (a i)
    ∀ c : ∀ i j, Γ(M,V i ⊓ V j),
      (∀ (i j k : ι) (W : X.Opens) (hi : W ≤ V i) (hj : W ≤ V j) (hk : W ≤ V k),
        M.presheaf.map (homOfLE (le_inf hi hj)).op (c i j) +
          M.presheaf.map (homOfLE (le_inf hj hk)).op (c j k) =
          M.presheaf.map (homOfLE (le_inf hi hk)).op (c i k)) →
      ∃ d : ∀ i, Γ(M,V i), ∀ i j,
        M.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (d i) -
          M.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (d j) = c i j := by
  classical
  intro V c hc
  let R := Γ(X,U)
  let K := FractionRing R
  let fr (p : R) (hp : p ≠ 0) : Γ(M,X.basicOpen p) →+ K :=
    nativeFramedFractionSections M U hU e p hp
  let W₂ (i j : ι) := X.basicOpen (a i * a j)
  have h₂ (i j : ι) : W₂ i j = V i ⊓ V j := X.basicOpen_mul (a i) (a j)
  let l₂ (i j : ι) : W₂ i j ⟶ V i ⊓ V j := homOfLE (h₂ i j).le
  let c₂ (i j : ι) : Γ(M,W₂ i j) := M.presheaf.map (l₂ i j).op (c i j)
  let cF (i j : ι) : K := fr (a i * a j) (mul_ne_zero (ha i) (ha j)) (c₂ i j)
  have read (i j : ι) (p : R) (hp : p ≠ 0)
      (hi : X.basicOpen p ≤ V i) (hj : X.basicOpen p ≤ V j) :
      fr p hp (M.presheaf.map (homOfLE (le_inf hi hj)).op (c i j)) = cF i j := by
    let l : X.basicOpen p ≤ W₂ i j := (le_inf hi hj).trans (h₂ i j).ge
    have he : M.presheaf.map (homOfLE (le_inf hi hj)).op (c i j) =
        M.presheaf.map (homOfLE l).op (c₂ i j) :=
      (EPI.NativeSectionNaturality.restrict_comp _ (homOfLE l) (l₂ i j) (c i j)).symm
    exact (congrArg (fun t => fr p hp t) he).trans
      (native_framed_fraction_section_restrict M U hU e (a i * a j) p
        (mul_ne_zero (ha i) (ha j)) hp l (c₂ i j))
  have hcF (i j k : ι) : cF i j + cF j k = cF i k := by
    let p : R := (a i * a j) * a k
    have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero (ha i) (ha j)) (ha k)
    have hijk : X.basicOpen p = (V i ⊓ V j) ⊓ V k :=
      (X.basicOpen_mul (a i * a j) (a k)).trans (congrArg (fun W => W ⊓ V k) (h₂ i j))
    have hi : X.basicOpen p ≤ V i := hijk.le.trans (inf_le_left.trans inf_le_left)
    have hj : X.basicOpen p ≤ V j := hijk.le.trans (inf_le_left.trans inf_le_right)
    have hk : X.basicOpen p ≤ V k := hijk.le.trans inf_le_right
    exact (congrArg₂ (· + ·) (read i j p hp hi hj).symm (read j k p hp hj hk).symm).trans
      ((map_add (fr p hp) _ _).symm.trans
        ((congrArg (fun t => fr p hp t) (hc i j k (X.basicOpen p) hi hj hk)).trans
          (read i k p hp hi hk)))
  let α (i : ι) := nativeAffinePrincipalFraction U hU (a i) (ha i)
  let A (i : ι) : Submodule R K := (α i).range.toSubmodule
  have clear (i j : ι) : ∃ n : ℕ, (a j ^ n) • cF i j ∈ A i := by
    let x : Γ(X,W₂ i j) :=
      (nativeSubopenBasis M U e (W₂ i j) (X.basicOpen_le _)).symm (c₂ i j)
    let _ : IsLocalization.Away (a i) Γ(X,V i) := hU.isLocalization_basicOpen (a i)
    let _ : IsLocalization.Away (a i * a j) Γ(X,W₂ i j) := hU.isLocalization_basicOpen (a i * a j)
    exact actual_principal_fraction_clear_other K (a i) (a j) (ha i) (ha j)
      Γ(X,V i) Γ(X,W₂ i j) x
  obtain ⟨D,hD⟩ := native_principal_cover_contract_cocycle a hspan A cF hcF clear
  have hLift (i : ι) : ∃ x : Γ(X,V i), α i x = D i := (D i).property
  choose x hx using hLift
  let d (i : ι) : Γ(M,V i) := nativeSubopenBasis M U e (V i) (X.basicOpen_le _) (x i)
  have hd (i : ι) : fr (a i) (ha i) (d i) = (D i : K) :=
    (native_framed_fraction_section_frame_value M U hU e (a i) (ha i) (x i)).trans (hx i)
  refine ⟨d,?_⟩
  intro i j
  let l : W₂ i j ≤ V i := (h₂ i j).le.trans inf_le_left
  let r : W₂ i j ≤ V j := (h₂ i j).le.trans inf_le_right
  have hW :
      M.presheaf.map (homOfLE l).op (d i) - M.presheaf.map (homOfLE r).op (d j) =
        c₂ i j := by
    apply native_framed_fraction_section_injective M U hU e (a i * a j) (mul_ne_zero (ha i) (ha j))
    change fr (a i * a j) _ (_ - _) = cF i j
    rw [map_sub]
    exact (congrArg₂ (· - ·)
      ((native_framed_fraction_section_restrict M U hU e (a i) (a i * a j)
        (ha i) (mul_ne_zero (ha i) (ha j)) l (d i)).trans (hd i))
      ((native_framed_fraction_section_restrict M U hU e (a j) (a i * a j)
        (ha j) (mul_ne_zero (ha i) (ha j)) r (d j)).trans (hd j))).trans (hD i j)
  let _ : IsIso (l₂ i j) := homOfLE_isIso_of_eq _ (h₂ i j)
  apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map (l₂ i j).op)).injective
  rw [map_sub]
  exact (congrArg₂ (· - ·) (EPI.NativeSectionNaturality.restrict_comp _ (l₂ i j) (homOfLE inf_le_left) (d i))
    (EPI.NativeSectionNaturality.restrict_comp _ (l₂ i j) (homOfLE inf_le_right) (d j))).trans hW

end
end BiranII.NativeAffineFramedCocycleContraction
