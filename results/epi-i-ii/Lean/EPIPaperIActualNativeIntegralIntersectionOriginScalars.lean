import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! Actual local overlap restriction is injective on an integral scheme, and the
field-valued marked evaluation of actual base scalars equals the original base field
homomorphism. The latter is the literal appLE/ΓSpec naturality square, not a selected
coefficient isomorphism. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry
universe u
variable {D : Scheme.{u}} [IsIntegral D]
variable {R F : Type u} [CommRing R] [Field F]

theorem actual_native_integral_intersection_origin_scalars
    (p : D ⟶ Spec (.of R)) (q : Spec (.of F) ⟶ D) (c : R →+* F)
    (h : q ≫ p = Spec.map (CommRingCat.ofHom c))
    (U W : D.Opens) [Nonempty U] (hW : ⊤ ≤ q ⁻¹ᵁ W) :
    let V := W ⊓ U
    let l : V ⟶ W := homOfLE inf_le_left
    let j : Γ(D,W) →+* Γ(D,V) := (D.presheaf.map l.op).hom
    let ε : Γ(D,W) →+* F := (q.appLE W ⊤ hW ≫ (Scheme.ΓSpecIso (.of F)).hom).hom
    let cW : R →+* Γ(D,W) :=
      (D.presheaf.map W.leTop.op).hom.comp ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom
    Function.Injective j ∧ ε.comp cW = c := by
  intro V l j ε cW
  let k := IsLocalRing.closedPoint F
  have hqW : q k ∈ W := hW (Opens.mem_top k)
  let _ : Nonempty W := ⟨⟨q k,hqW⟩⟩
  have hηU : genericPoint D ∈ U :=
    ((genericPoint_spec D).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
  have hηW : genericPoint D ∈ W :=
    ((genericPoint_spec D).mem_open_set_iff W.isOpen).mpr (by simpa using (inferInstance : Nonempty W))
  have hηV : genericPoint D ∈ V := ⟨hηW,hηU⟩
  constructor
  · intro a b hab
    let _ : Nonempty V := ⟨⟨genericPoint D,hηV⟩⟩
    exact map_injective_of_isIntegral D l hab
  · have hA : D.presheaf.map W.leTop.op ≫ q.appLE W ⊤ hW = q.appTop :=
      (q.map_appLE hW W.leTop.op).trans (q.appLE_eq_app (U := ⊤))
    have hB : p.appTop ≫ q.appTop = (Spec.map (CommRingCat.ofHom c)).appTop :=
      (Scheme.Hom.comp_appTop q p).symm.trans (congrArg Scheme.Hom.appTop h)
    have hC := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom c)
    apply RingHom.ext
    intro a
    change (Scheme.ΓSpecIso (.of F)).hom
      (q.appLE W ⊤ hW (D.presheaf.map W.leTop.op (p.appTop ((Scheme.ΓSpecIso (.of R)).inv a)))) = c a
    have hA' := ConcreteCategory.congr_hom hA (p.appTop ((Scheme.ΓSpecIso (.of R)).inv a))
    have hB' := ConcreteCategory.congr_hom hB ((Scheme.ΓSpecIso (.of R)).inv a)
    have hC' := ConcreteCategory.congr_hom hC ((Scheme.ΓSpecIso (.of R)).inv a)
    exact (congrArg (fun s : Γ(Spec (.of F),⊤) => (Scheme.ΓSpecIso (.of F)).hom s)
      (hA'.trans hB')).trans
        (hC'.trans (congrArg c (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of R)) a)))

/-! Both restrictions of the original base ring coincide on the same intersection.
This is the literal native coefficient square needed to restrict polynomial relations. -/
omit [IsIntegral D] in
theorem actual_native_intersection_base_scalars
    (p : D ⟶ Spec (.of R)) (U W : D.Opens) :
    let V := W ⊓ U
    let l : V ⟶ W := homOfLE inf_le_left
    let r : V ⟶ U := homOfLE inf_le_right
    let cT : R →+* Γ(D,⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom
    let cW := (D.presheaf.map W.leTop.op).hom.comp cT
    let cU := (D.presheaf.map U.leTop.op).hom.comp cT
    (D.presheaf.map r.op).hom.comp cU = (D.presheaf.map l.op).hom.comp cW := by
  intro V l r cT cW cU
  have h : U.leTop.op ≫ r.op = W.leTop.op ≫ l.op := Subsingleton.elim _ _
  have hMap : D.presheaf.map U.leTop.op ≫ D.presheaf.map r.op =
      D.presheaf.map W.leTop.op ≫ D.presheaf.map l.op :=
    (D.presheaf.map_comp _ _).symm.trans
      ((congrArg D.presheaf.map h).trans (D.presheaf.map_comp _ _))
  apply RingHom.ext
  intro a
  exact ConcreteCategory.congr_hom hMap (cT a)

end
end EPI.NativeConormalRatio
