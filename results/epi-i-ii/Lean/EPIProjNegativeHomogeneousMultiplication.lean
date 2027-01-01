import EPIProjHomogeneousSectionFrame

/-! The native multiplication by a literal homogeneous section
O(-D) → O, keeping its exact local fractional coefficient.
No optional Tau MulSection/LocalTriviality/Image head is used. -/
noncomputable section
namespace EPI.ProjNegativeHomogeneousMultiplication
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjHomogeneousSectionFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

private def zeroLin (n : ℤ) (h : n = 0) (U : (Proj G).Opens) :
    Γ(Proj.twistingSheaf G n,U) ≃ₗ[Γ(Proj G,U)] Γ(Proj G,U) := by
  subst n
  exact (Proj.sectionsLinearEquivTwistingSheafZero G U).symm

private theorem zeroLin_val (n : ℤ) (h : n = 0) (U : (Proj G).Opens)
    (s : Γ(Proj.twistingSheaf G n,U)) (x : U) :
    ((zeroLin G n h U s).val x).val = s.val x := by
  subst n
  exact Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val (𝒜 := G) U s x

private theorem zeroLin_res (n : ℤ) (h : n = 0) {U V : (Proj G).Opens} (i : V ⟶ U)
    (s : Γ(Proj.twistingSheaf G n,U)) :
    zeroLin G n h V ((Proj.twistingSheaf G n).presheaf.map i.op s) =
      (Proj G).presheaf.map i.op (zeroLin G n h U s) := by
  subst n
  let e := Proj.sectionsLinearEquivTwistingSheafZero G V
  let f := Proj.sectionsLinearEquivTwistingSheafZero G U
  apply e.injective
  change e (e.symm ((Proj.twistingSheaf G 0).presheaf.map i.op s)) =
    e ((Proj G).presheaf.map i.op (f.symm s))
  rw [e.apply_symm_apply, Proj.sectionsLinearEquivTwistingSheafZero_res, f.apply_symm_apply]

def negativeHomogeneousMulLinear {D : ℕ} (F : A) (hF : F ∈ G D) (U : (Proj G).Opens) :
    Γ(Proj.twistingSheaf G (-(D : ℤ)),U) →ₗ[Γ(Proj G,U)] Γ(Proj G,U) :=
  (zeroLin G (-(D : ℤ)+D) (neg_add_cancel (D : ℤ)) U).toLinearMap.comp
    ((Proj.twistingSheaf.mul G U (-(D : ℤ)) (D : ℤ)).flip (homogeneousFrame G F hF U))

theorem negativeHomogeneousMulLinear_val {D : ℕ} (F : A) (hF : F ∈ G D)
    (U : (Proj G).Opens) (s : Γ(Proj.twistingSheaf G (-(D : ℤ)),U)) (x : U) :
    ((negativeHomogeneousMulLinear G F hF U s).val x).val =
      s.val x * (homogeneousFrame G F hF U).val x :=
  (zeroLin_val G (-(D : ℤ)+D) (neg_add_cancel (D : ℤ)) U _ x).trans
    (Proj.twistingSheaf.mul_apply s (homogeneousFrame G F hF U) x)

theorem negativeHomogeneousMulLinear_restrict {D : ℕ} (F : A) (hF : F ∈ G D)
    {U V : (Proj G).Opens} (i : V ⟶ U) (s : Γ(Proj.twistingSheaf G (-(D : ℤ)),U)) :
    negativeHomogeneousMulLinear G F hF V ((Proj.twistingSheaf G (-(D : ℤ))).presheaf.map i.op s) =
      (Proj G).presheaf.map i.op (negativeHomogeneousMulLinear G F hF U s) := by
  change zeroLin G (-(D : ℤ)+D) (neg_add_cancel (D : ℤ)) V
      (Proj.twistingSheaf.mul G V (-(D : ℤ)) (D : ℤ)
        ((Proj.twistingSheaf G (-(D : ℤ))).presheaf.map i.op s) (homogeneousFrame G F hF V)) = _
  have hR : (Proj.twistingSheaf G (D : ℤ)).presheaf.map i.op (homogeneousFrame G F hF U) =
      homogeneousFrame G F hF V := Proj.res_toTwistingSheaf rfl i ⟨F,hF⟩
  rw [← hR, ← Proj.twistingSheaf.res_mul]
  exact zeroLin_res G (-(D : ℤ)+D) (neg_add_cancel (D : ℤ)) i _

def negativeHomogeneousMultiplication {D : ℕ} (F : A) (hF : F ∈ G D) :
    Proj.twistingSheaf G (-(D : ℤ)) ⟶ SheafOfModules.unit (Proj G).ringCatSheaf where
  val.app U := by
    letI : CommRing ((Proj G).ringCatSheaf.obj.obj U) :=
      inferInstanceAs (CommRing ((Proj G).presheaf.obj U))
    exact ModuleCat.ofHom (X := (Proj.twistingSheaf G (-(D : ℤ))).val.obj U)
      (Y := (SheafOfModules.unit (Proj G).ringCatSheaf).val.obj U)
      (negativeHomogeneousMulLinear G F hF U.unop)
  val.naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact negativeHomogeneousMulLinear_restrict G F hF i.unop s

theorem negativeHomogeneousMultiplication_app {D : ℕ} (F : A) (hF : F ∈ G D)
    (U : (Proj G).Opens) (s : Γ(Proj.twistingSheaf G (-(D : ℤ)),U)) :
    (negativeHomogeneousMultiplication G F hF).app U s =
      negativeHomogeneousMulLinear G F hF U s := rfl

end EPI.ProjNegativeHomogeneousMultiplication
