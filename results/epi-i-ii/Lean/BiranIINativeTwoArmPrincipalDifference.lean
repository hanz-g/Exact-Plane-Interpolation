import BiranIINativePrincipalSectionPower
import BiranIINativePrincipalSignedDifference
import BiranIINativeTwoArmPrincipalPreimage

/-! The three denominators in the preceding native section comparison
are now the pullbacks of a single coefficient along the original map
to the base; the target of the signed difference is the literal
intersection of the two shrunk source opens. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open BiranII.NativePrincipalSectionPower
open BiranII.NativePrincipalSignedDifference
open BiranII.NativeTwoArmPrincipalPreimage

namespace BiranII.NativeTwoArmPrincipalDifference
universe u
set_option autoImplicit false
noncomputable section

private theorem to_actual_intersection {X : Scheme.{u}} (M : X.Modules)
    (U V O : X.Opens) (hO : O = U ⊓ V) (l : O ⟶ U) (r : O ⟶ V)
    (h : Function.Surjective (fun p : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map l.op p.1 - M.presheaf.map r.op p.2)) :
    Function.Surjective (fun p : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p.1 -
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op p.2) := by
  subst O
  exact h

theorem actual_native_two_arm_principal_difference
    {X Y : Scheme.{u}} (p : X ⟶ Y) (D : Y.Opens) (s : Γ(Y,D)) (M : X.Modules)
    (U V : X.Opens) (hu : U ≤ p ⁻¹ᵁ D) (hv : V ≤ p ⁻¹ᵁ D)
    (hCover : U ⊔ V = p ⁻¹ᵁ D)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen (U ⊓ V))
    (xU : Γ(M,U)) (xV : Γ(M,V)) (xW : Γ(M,U ⊓ V))
    (hU0 : Function.Bijective (fun r : Γ(X,U) => r • xU))
    (hV0 : Function.Bijective (fun r : Γ(X,V) => r • xV))
    (hW0 : Function.Bijective (fun r : Γ(X,U ⊓ V) => r • xW))
    (hD : Function.Surjective (fun z : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op z.1 -
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op z.2)) :
    let W := U ⊓ V
    let a := p.appLE D U hu s
    let b := p.appLE D V hv s
    let c := p.appLE D W (inf_le_left.trans hu) s
    let U' := X.basicOpen a
    let V' := X.basicOpen b
    let W' := X.basicOpen c
    Function.Bijective (fun r : Γ(X,U') =>
      r • M.presheaf.map (homOfLE (X.basicOpen_le a)).op xU) →
    Function.Bijective (fun r : Γ(X,V') =>
      r • M.presheaf.map (homOfLE (X.basicOpen_le b)).op xV) →
    Function.Bijective (fun r : Γ(X,W') =>
      r • M.presheaf.map (homOfLE (X.basicOpen_le c)).op xW) →
    Function.Surjective (fun z : Γ(M,U') × Γ(M,V') =>
      M.presheaf.map (homOfLE (inf_le_left : U' ⊓ V' ≤ U')).op z.1 -
      M.presheaf.map (homOfLE (inf_le_right : U' ⊓ V' ≤ V')).op z.2) := by
  intro W a b c U' V' W' hU1 hV1 hW1
  obtain ⟨_,hO,h_a,h_b⟩ :=
    actual_native_two_arm_principal_preimage p D s U V hu hv hCover
  have hO' : W' = U' ⊓ V' := hO
  let l : W ⟶ U := homOfLE inf_le_left
  let r : W ⟶ V := homOfLE inf_le_right
  let l' : W' ⟶ U' := homOfLE (hO'.le.trans inf_le_left)
  let r' : W' ⟶ V' := homOfLE (hO'.le.trans inf_le_right)
  obtain ⟨_,hUn,_⟩ := actual_native_principal_section_power M U hU a xU hU0 hU1
  obtain ⟨_,hVn,_⟩ := actual_native_principal_section_power M V hV b xV hV0 hV1
  obtain ⟨hWn,_,hWi⟩ := actual_native_principal_section_power M W hW c xW hW0 hW1
  have hs := actual_native_principal_signed_difference M U V W a b c l r h_a h_b
    l' r' hWn hUn hVn hWi hD
  exact to_actual_intersection M U' V' W' hO' l' r' hs

end
end BiranII.NativeTwoArmPrincipalDifference
