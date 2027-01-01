import EPIActualNativeFramedCoefficientTransition

/-! The exact exponents in Paper I §13.3 from the two native module
frames, before choosing a model for their actual overlap ring. Units
and signed powers are not replaced by divisions of polynomials. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeFramedCoefficientTransition
open scoped AlgebraicGeometry

namespace EPIPaperI.CobleWNativeBidegree
universe u

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem unit_cross_multiply_to_signed_power {R : Type u} [CommRing R]
    (y : Rˣ) (a b : ℤ) (c₀ c₁ : R)
    (h : c₀ * (↑(y^a) : R) = (↑(y^b) : R) * c₁) :
    c₀ = c₁ * (↑(y^(b-a)) : R) := by
  have hc : (↑(y^a) : R) * (↑(y^(-a)) : R) = 1 := by
    rw [← Units.val_mul,← zpow_add,add_neg_cancel,zpow_zero,Units.val_one]
  calc
    c₀ = (c₀ * (↑(y^a) : R)) * (↑(y^(-a)) : R) := by
      rw [mul_assoc,hc,mul_one]
    _ = ((↑(y^b) : R) * c₁) * (↑(y^(-a)) : R) :=
      congrArg (fun z : R => z * (↑(y^(-a)) : R)) h
    _ = c₁ * ((↑(y^b) : R) * (↑(y^(-a)) : R)) := by ac_rfl
    _ = _ := by rw [← Units.val_mul,← zpow_add,sub_eq_add_neg]

private theorem horizontal_target_scalar {R : Type u} [CommRing R]
    (y : Rˣ) (d q : ℕ) :
    (↑(y^(2*(q : ℤ))) : R) *
      ((↑(y^(-(40*(q : ℤ)))) : R) * (↑(y^(6*(d : ℤ))) : R)) =
      (↑(y^(6*(d : ℤ)-38*(q : ℤ))) : R) := by
  rw [← Units.val_mul,← Units.val_mul,← zpow_add,← zpow_add]
  exact congrArg (fun b : ℤ => (↑(y^b) : R)) (by ring)

variable {X : Scheme.{u}} {A B : X.Modules}

/-- The horizontal W-twist, old exceptional power and hyperplane
frames contribute respectively 2q, -40q and 6d to the target
frame, while the original source contributes -20t. -/
theorem actual_horizontal_Hom_coefficient_of_native_bidegree
    (s : A ⟶ B) (a₀ a₁ : O X ≅ A) (b₀ b₁ : O X ≅ B)
    (y : (Γ(X,⊤))ˣ) (d q t : ℕ) (c₀ c₁ : Γ(X,⊤))
    (hA : a₁.hom = (O X).globalSectionsSmul
      (↑(y^(-(20*(t : ℤ)))) : Γ(X,⊤)) ≫ a₀.hom)
    (hB : b₁.hom = (O X).globalSectionsSmul
      ((↑(y^(2*(q : ℤ))) : Γ(X,⊤)) *
        ((↑(y^(-(40*(q : ℤ)))) : Γ(X,⊤)) * (↑(y^(6*(d : ℤ))) : Γ(X,⊤)))) ≫ b₀.hom)
    (h₀ : a₀.hom ≫ s = (O X).globalSectionsSmul c₀ ≫ b₀.hom)
    (h₁ : a₁.hom ≫ s = (O X).globalSectionsSmul c₁ ≫ b₁.hom) :
    c₀ = c₁ * (↑(y^(6*(d : ℤ)+20*(t : ℤ)-38*(q : ℤ))) : Γ(X,⊤)) := by
  have hB' : b₁.hom = (O X).globalSectionsSmul
      (↑(y^(6*(d : ℤ)-38*(q : ℤ))) : Γ(X,⊤)) ≫ b₀.hom :=
    hB.trans (congrArg (fun r : Γ(X,⊤) => (O X).globalSectionsSmul r ≫ b₀.hom)
      (horizontal_target_scalar y d q))
  have hc := actual_frame_coefficient_cross_multiply s a₀ a₁ b₀ b₁ _ _ c₀ c₁ hA hB' h₀ h₁
  have H := unit_cross_multiply_to_signed_power y _ _ c₀ c₁ hc
  have hx : (6*(d : ℤ)-38*(q : ℤ)) - (-(20*(t : ℤ))) =
      6*(d : ℤ)+20*(t : ℤ)-38*(q : ℤ) := by ring
  exact H.trans (congrArg (fun r : ℤ => c₁ * (↑(y^r) : Γ(X,⊤))) hx)

/-- Only the actual exceptional power changes frame in the vertical
direction; both base frames are unchanged. -/
theorem actual_vertical_Hom_coefficient_of_native_bidegree
    (s : A ⟶ B) (a₀ a₁ : O X ≅ A) (b₀ b₁ : O X ≅ B)
    (z : (Γ(X,⊤))ˣ) (q : ℕ) (c₀ c₁ : Γ(X,⊤))
    (hA : a₁.hom = a₀.hom)
    (hB : b₁.hom = (O X).globalSectionsSmul (↑(z^q) : Γ(X,⊤)) ≫ b₀.hom)
    (h₀ : a₀.hom ≫ s = (O X).globalSectionsSmul c₀ ≫ b₀.hom)
    (h₁ : a₁.hom ≫ s = (O X).globalSectionsSmul c₁ ≫ b₁.hom) :
    c₀ = c₁ * (↑(z^q) : Γ(X,⊤)) := by
  have hA' : a₁.hom = (O X).globalSectionsSmul 1 ≫ a₀.hom := by
    rw [globalSectionsSmul_one,Category.id_comp,hA]
  have H := actual_frame_coefficient_cross_multiply s a₀ a₁ b₀ b₁ 1 _ c₀ c₁ hA' hB h₀ h₁
  exact (mul_one c₀).symm.trans (H.trans (mul_comm _ _))

theorem paper_horizontal_degree_readback (d q m t : ℕ) (h : t+m = 2*q) :
    6*(d : ℤ)+20*(t : ℤ)-38*(q : ℤ) = 6*(d : ℤ)-20*(m : ℤ)+2*(q : ℤ) := by
  omega

end EPIPaperI.CobleWNativeBidegree
