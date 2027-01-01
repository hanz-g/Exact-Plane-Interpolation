import EPIThinProjTwistLocalFrame

/-! Native multiplication by a homogeneous form between actual signed
Proj twists. On each degree-one chart its scalar is the original
degree-zero fraction F/f^D, even across the sign boundary. -/
noncomputable section
namespace EPI.ProjSignedHomogeneousShift
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules Proj.twistingSheaf
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {D : ℕ} (F : A) (hF : F ∈ G D)

private def topForm : Γ(Proj.twistingSheaf G (D : ℤ),⊤) :=
  Proj.toTwistingSheaf G rfl ⊤ ⟨F,hF⟩

def signedHomogeneousShift (n : ℤ) :
    Proj.twistingSheaf G n ⟶ Proj.twistingSheaf G (n+(D : ℤ)) where
  val.app V := ModuleCat.ofHom
    (X := (Proj.twistingSheaf G n).val.obj V)
    (Y := (Proj.twistingSheaf G (n+(D : ℤ))).val.obj V)
    ((Proj.twistingSheaf.mul G V.unop n (D : ℤ)).flip
      ((Proj.twistingSheaf G (D : ℤ)).presheaf.map V.unop.leTop.op (topForm G F hF)))
  val.naturality _ := rfl

theorem signedHomogeneousShift_value (n : ℤ) (V : (Proj G).Opens)
    (s : Γ(Proj.twistingSheaf G n,V)) (x : V) :
    ((signedHomogeneousShift G F hF n).app V s).val x = s.val x * Localization.mk F 1 := by
  change s.val x * (topForm G F hF).val ⟨x.val,V.leTop.le x.property⟩ = _
  exact congrArg (fun y => s.val x * y)
    (Proj.toTwistingSheaf_apply_apply rfl ⊤ ⟨F,hF⟩ ⟨x.val,V.leTop.le x.property⟩)

variable {f : A} (hf : f ∈ G 1) (V : (Proj G).Opens) (hV : V ≤ Proj.basicOpen G f)

abbrev signedHomogeneousChartCoeff : Γ(Proj G,V) :=
  (Proj G).presheaf.map (homOfLE hV).op
    (Proj.awayToSection G f (Away.mk G hf D F (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hF)))

theorem signedHomogeneousChartCoeff_value (x : V) :
    ((signedHomogeneousChartCoeff G F hF hf V hV).val x).val =
      Localization.mk F ⟨f^D,fun h => hV x.property (x.val.isPrime.mem_of_pow_mem D h)⟩ :=
  Proj.val_awayToSection_mk_apply (𝒜 := G) hf D F
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hF) ⟨x.val,hV x.property⟩

private theorem compare_signed_fracs {S : Submonoid A} (y a : A) (n : ℤ)
    (u v w : S) (hu : (u : A) = y^(-n).toNat)
    (hv : (v : A) = y^(-(n+(D : ℤ))).toNat) (hw : (w : A) = y^D) :
    Localization.mk (y^n.toNat) u * Localization.mk a (1 : S) =
      Localization.mk a w * Localization.mk (y^(n+(D : ℤ)).toNat) v := by
  rw [Localization.mk_mul,Localization.mk_mul,mul_one]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change ((w : A) * (v : A)) * (y^n.toNat * a) =
    (u : A) * (a * y^(n+(D : ℤ)).toNat)
  rw [hu,hv,hw]
  have hn := Int.toNat_sub_toNat_neg n
  have hnD := Int.toNat_sub_toNat_neg (n+(D : ℤ))
  have h : n.toNat + (D + (-(n+(D : ℤ))).toNat) =
      (n+(D : ℤ)).toNat + (-n).toNat := by omega
  calc
    _ = a * y^(n.toNat + (D + (-(n+(D : ℤ))).toNat)) := by rw [pow_add,pow_add]; ac_rfl
    _ = a * y^((n+(D : ℤ)).toNat + (-n).toNat) := by rw [h]
    _ = _ := by rw [pow_add]; ac_rfl

theorem signedHomogeneousShift_on_chart_frame (n : ℤ) :
    (signedHomogeneousShift G F hF n).app V (epiThinChartGenerator n f hf V hV) =
      signedHomogeneousChartCoeff G F hF hf V hV • epiThinChartGenerator (n+(D : ℤ)) f hf V hV := by
  apply Proj.twistingSheaf.ext
  intro x
  rw [signedHomogeneousShift_value,Proj.twistingSheaf.smul_apply,
      signedHomogeneousChartCoeff_value,epiThinChartGenerator_apply,epiThinChartGenerator_apply]
  exact compare_signed_fracs (D := D) f F n _ _ _ rfl rfl rfl

end EPI.ProjSignedHomogeneousShift
