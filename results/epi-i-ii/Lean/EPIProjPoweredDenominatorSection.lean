import EPIProjNegativeHomogeneousFrameCoefficient

/-! Reading a homogeneous fraction on the same native subopen
does not change when f^D is used once or f is used D times.
This compares actual projective structural sections. -/
noncomputable section
namespace EPI.ProjNegativeHomogeneousMultiplication
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

omit [CommRing A] [AddSubgroupClass σ A] [GradedRing G] in
private theorem coeffMem {D : ℕ} {F : A} (hF : F ∈ G D) :
    F ∈ G (D • 1) := by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hF

theorem actual_powered_denominator_section {D : ℕ} {F f : A}
    (hf : f ∈ G 1) (hfD : f^D ∈ G D) (hF : F ∈ G D)
    (V : (Proj G).Opens) (hV : V ≤ Proj.basicOpen G (f^D)) (hV' : V ≤ Proj.basicOpen G f) :
    (Proj G).presheaf.map (homOfLE hV).op (Proj.awayToSection G (f^D)
      (Away.mk G hfD 1 F (by simpa only [one_nsmul] using hF))) =
    (Proj G).presheaf.map (homOfLE hV').op (Proj.awayToSection G f
      (Away.mk G hf D F (coeffMem G hF))) := by
  refine Subtype.ext (funext fun (x : V) => HomogeneousLocalization.val_injective _ ?_)
  let y : Proj.basicOpen G (f^D) := ⟨x.val,hV x.property⟩
  let z : Proj.basicOpen G f := ⟨x.val,hV' x.property⟩
  let s : Ideal.primeCompl x.val.asHomogeneousIdeal.toIdeal (hp := x.val.isPrime) :=
    ⟨f^D,hV x.property⟩
  have h₁ : ((Proj.awayToSection G (f^D)
    (Away.mk G hfD 1 F (by simpa only [one_nsmul] using hF))).val y).val = Localization.mk F s := by
    simpa only [pow_one,s] using Proj.val_awayToSection_mk_apply (𝒜 := G) hfD 1 F
      (by simpa only [one_nsmul] using hF) y
  have h₂ : ((Proj.awayToSection G f
    (Away.mk G hf D F (coeffMem G hF))).val z).val = Localization.mk F s :=
    Proj.val_awayToSection_mk_apply (𝒜 := G) hf D F (coeffMem G hF) z
  exact h₁.trans h₂.symm

end EPI.ProjNegativeHomogeneousMultiplication
