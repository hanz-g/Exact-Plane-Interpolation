import EPIPaperISexticOriginalCobleOldActualCartierProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The literal old total sextic, divided twice by the actual old
exceptional equation, gives a regular principal residual on the same
old native Rees chart. In particular this applies to the true index
whose normalization coefficient is the fixed polynomial P(X/Z). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev B (t : actualReesIndex (J K)) := actualReesChart (J K) t
private abbrev T (t : actualReesIndex (J K)) := Spec (CommRingCat.of (B K t))
private abbrev G (t : actualReesIndex (J K)) := Γ(T K t,⊤)
private abbrev a (t : actualReesIndex (J K)) := originalCobleOldReesAffineToGlued K t
private abbrev S (t : actualReesIndex (J K)) : Ideal (G K t) :=
  ((originalCobleStrictTransformIdeal K).comap (a K t)).ideal
    ⟨⊤,isAffineOpen_top (T K t)⟩

abbrev originalCobleOldNativeFrameRadius (t : actualReesIndex (J K)) : G K t :=
  (Scheme.ΓSpecIso (CommRingCat.of (B K t))).inv (originalCobleOldReesExceptionalRadius K t)
abbrev originalCobleOldNativeFrameTotal (t : actualReesIndex (J K)) : G K t :=
  (Scheme.ΓSpecIso (CommRingCat.of (B K t))).inv (originalCobleOldReesSexticPullback K t)

private theorem principal_factor_from_ideal_product {A : Type u} [CommRing A]
    (D : Ideal A) (u F : A) (hu : IsRegular u) (hF : IsRegular F)
    (h : Ideal.span (Set.singleton F) = (Ideal.span (Set.singleton u))^2 * D) :
    ∃ g : A, IsRegular g ∧ D = Ideal.span (Set.singleton g) ∧ F=u^2*g := by
  have h' : Ideal.span (Set.singleton F) = (Ideal.span (Set.singleton (u^2))) * D :=
    h.trans (congrArg (fun L : Ideal A => L*D) (Ideal.span_singleton_pow u 2))
  have hmem : F ∈ (Ideal.span (Set.singleton (u^2))) * D :=
    (congrArg (fun I : Ideal A => F∈I) h').mp (Ideal.mem_span_singleton_self F)
  obtain ⟨g,hg,he⟩ := Ideal.mem_span_singleton_mul.mp hmem
  have hReg : IsRegular (u^2*g) := he.symm ▸ hF
  refine ⟨g,hReg.of_mul_right,le_antisymm ?_ (Ideal.span_le.mpr ?_),he.symm⟩
  · intro x hx
    have hh : u^2*x ∈ Ideal.span (Set.singleton F) :=
      (congrArg (fun I : Ideal A => u^2*x ∈ I) h').mpr
        (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (u^2)) hx)
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hh
    have hEq : u^2*x = u^2*(g*b) :=
      hb.trans ((congrArg (fun w => w*b) he.symm).trans (mul_assoc _ _ _))
    exact Ideal.mem_span_singleton.mpr ⟨b,(hu.pow 2).left hEq⟩
  · exact fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hg

private theorem originalTotalReesPolynomial_nonzero (t : actualReesIndex (J K)) :
    originalCobleOldReesSexticPullback K t ≠ 0 := by
  let h : Poly₂ K →+* K := MvPolynomial.eval₂Hom (RingHom.id K) (fun _ => 0)
  have hF : h (literalOriginalY0Equation K) = -(5277319168 : K) := by
    rw [literalOriginalY0Equation_map K h]
    have h₀ : h (MvPolynomial.X (0 : Fin 2)) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
    have h₁ : h (MvPolynomial.X (1 : Fin 2)) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
    rw [h₀,h₁]
    norm_num [literalOriginalY0Scalar]
  intro hzero
  rw [originalCobleOldReesSexticPullback_eq_polynomial K t] at hzero
  have hh : literalOriginalY0Equation K = 0 :=
    actualReesChart_coeff_injective (J K) t (hzero.trans (map_zero _).symm)
  have hz : -(5277319168 : K) = 0 := hF.symm.trans ((congrArg h hh).trans (map_zero h))
  norm_num at hz

theorem originalCobleOldRees_true_residual_regular_frame
    (t : actualReesIndex (J K)) :
    ∃ g : G K t, IsRegular g ∧ S K t = Ideal.span (Set.singleton g) ∧
      originalCobleOldNativeFrameTotal K t = (originalCobleOldNativeFrameRadius K t)^2*g := by
  let L := Localization.Away t.val
  let _ : IsDomain L := Localization.Away.isDomain t.property.2
  let E : B K t ≃ₐ[Poly₂ K] (J K).affineBlowup t.val L :=
    reesAlgebra.awayEquivAffineBlowup L t.property.1
  let _ : IsDomain (B K t) := Function.Injective.isDomain E.toRingHom E.injective
  let e := Scheme.ΓSpecIso (CommRingCat.of (B K t))
  let _ : IsDomain (G K t) := Function.Injective.isDomain e.hom.hom
    (ConcreteCategory.bijective_of_isIso e.hom).injective
  let D := originalCobleStrictTransformIdeal K
  let Lold := originalCobleOldExceptionalIdeal K
  let F := (literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K)
  let f := equivOfIsAffine (X := T K t)
  let u := originalCobleOldNativeFrameRadius K t
  let z := originalCobleOldNativeFrameTotal K t
  have hJ : Lold.comap (a K t) = ofIdealTop (Ideal.span (Set.singleton u)) :=
    originalCobleOldExceptionalIdeal_on_every_actualReesChart K t
  have hF : F.comap (a K t) = ofIdealTop (Ideal.span (Set.singleton z)) := by
    have h := originalCobleOldReesTotalSexticIdeal K t
    let g := e.inv.hom
    let p := originalCobleOldReesSexticPullback K t
    have hs : g '' Set.singleton p = Set.singleton (g p) := Set.image_singleton
    exact h.trans (congrArg ofIdealTop ((Ideal.map_span g (Set.singleton p)).trans
      (congrArg Ideal.span hs)))
  have hG : F.comap (a K t) = (Lold.comap (a K t))^2 * D.comap (a K t) :=
    (congrArg (fun I => I.comap (a K t)) (originalCobleOld_total_sextic_eq_exceptional_sq_strict K)).trans
      ((comap_mul (Lold^2) D (a K t)).trans
        (congrArg (fun z => z * D.comap (a K t)) (comap_pow Lold (a K t) 2)))
  have hU : f (Lold.comap (a K t)) = Ideal.span (Set.singleton u) :=
    (congrArg f hJ).trans (f.apply_symm_apply _)
  have hT : f (F.comap (a K t)) = Ideal.span (Set.singleton z) :=
    (congrArg f hF).trans (f.apply_symm_apply _)
  have hProd : Ideal.span (Set.singleton z) = (Ideal.span (Set.singleton u))^2 * S K t := by
    calc
      _ = f (F.comap (a K t)) := hT.symm
      _ = f ((Lold.comap (a K t))^2 * D.comap (a K t)) := congrArg f hG
      _ = _ := by
        rw [map_mul,map_pow,hU]
        exact congrArg (fun M : Ideal (G K t) => Ideal.span (Set.singleton u) ^ 2 * M)
          (show f (D.comap (a K t)) = S K t from equivOfIsAffine_apply _)
  have hu : IsRegular u := by
    apply IsRegular.of_ne_zero
    intro hu₀
    have h := (congrArg e.hom hu₀)
    exact actualReesChart_generator_ne_zero (J K) t
      ((e.inv_hom_id_apply _).symm.trans (h.trans (map_zero e.hom.hom)))
  have hz : IsRegular z := by
    apply IsRegular.of_ne_zero
    intro hz₀
    have h := congrArg e.hom hz₀
    exact originalTotalReesPolynomial_nonzero K t
      ((e.inv_hom_id_apply _).symm.trans (h.trans (map_zero e.hom.hom)))
  exact principal_factor_from_ideal_product (S K t) u z hu hz hProd

end EPIPaperISexticProj.E0AlgebraicSpecialization
