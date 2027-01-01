import EPIActualNativeRegularIdealPullbackAtlases
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! A globally named regular-principal atlas forces every actual
principal generator on an affine open to be regular, by cofinal
restriction and sheaf separatedness. Also read the literal actual
closed affine quotient, with each original section preserved. -/
noncomputable section
namespace EPI.ActualRegularPrincipalClosedAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback EPI.ActualRegularPrincipalPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem affine_generator_regular_of_regular_principal_atlas
    {X : Scheme.{u}} (I : X.IdealSheafData) (hI : RegularPrincipalAroundEveryPoint I)
    (A : X.affineOpens) (a : Γ(X,A.val)) (ha : I.ideal A = Ideal.span (Set.singleton a)) :
    IsRegular a := by
  classical
  apply (Commute.isRegular_iff (fun r => mul_comm a r)).mpr
  intro b c h
  have hloc (x : A.val) : ∃ (U : X.Opens) (hUA : U ≤ A.val), x.val ∈ U ∧
      X.presheaf.map (homOfLE hUA).op b = X.presheaf.map (homOfLE hUA).op c := by
    obtain ⟨B,hB,d,hd,hD⟩ := hI x.val
    have hx : x.val ∈ A.val ⊓ B.val := ⟨x.property,hB⟩
    obtain ⟨U,hUa,hU,hUV⟩ := exists_isAffineOpen_mem_and_subset hx
    let U' : X.affineOpens := ⟨U,hUa⟩
    let hUA : U ≤ A.val := hUV.trans inf_le_left
    let hUB : U ≤ B.val := hUV.trans inf_le_right
    let f := X.presheaf.map (homOfLE hUA).op
    let a' := f a
    have ha' : I.ideal U' = Ideal.span (Set.singleton a') :=
      (I.map_ideal hUA).symm.trans ((congrArg (Ideal.map f.hom) ha).trans
        ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
    obtain ⟨e,he,heI⟩ := regularPrincipal_affine_shrink I B U' hUB d hd.left hD
    have hp : IsRegular a' := regular_of_regular_mem_principal he
      ((congrArg (fun L : Ideal Γ(X,U) => e ∈ L) ha').mp heI)
    refine ⟨U,hUA,hU,hp.left ?_⟩
    have hr := congrArg f.hom h
    simpa only [map_mul] using hr
  choose U hUA hx he using hloc
  have hC : A.val ≤ ⨆ x : A.val, U x := by
    intro x hxA
    exact Opens.mem_iSup.mpr ⟨⟨x,hxA⟩,hx ⟨x,hxA⟩⟩
  exact X.sheaf.eq_of_locally_eq' U A.val (fun x => homOfLE (hUA x)) hC b c he

def actual_closed_affine_quotient_equiv
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (A : Y.affineOpens) :
    (Γ(Y,A.val) ⧸ f.ker.ideal A) ≃+* Γ(X,f ⁻¹ᵁ A.val) :=
  (Ideal.quotEquivOfEq (f.ker_apply A)).trans
    ((f.app A.val).hom.quotientKerEquivOfSurjective (f.app_surjective A.val A.property))

theorem actual_closed_affine_quotient_equiv_apply_mk
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (A : Y.affineOpens) (a : Γ(Y,A.val)) :
    actual_closed_affine_quotient_equiv f A (Ideal.Quotient.mk (f.ker.ideal A) a) = f.app A.val a := by
  let I := f.ker.ideal A
  let q := (f.app A.val).hom
  let h : I = q.ker := f.ker_apply A
  let e := Ideal.quotEquivOfEq h
  let d := q.quotientKerEquivOfSurjective (f.app_surjective A.val A.property)
  change d (e (Ideal.Quotient.mk I a)) = q a
  exact (congrArg d (Ideal.quotEquivOfEq_mk h a)).trans
    (RingHom.quotientKerEquivOfSurjective_apply_mk (f.app_surjective A.val A.property) a)

end EPI.ActualRegularPrincipalClosedAffine
