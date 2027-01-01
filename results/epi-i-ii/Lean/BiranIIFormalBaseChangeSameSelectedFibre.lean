import BiranIINativeClosedLineSourceIso
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.PowerSeries.Basic

/-! Base change of the same selected family along its actual formal
branch. The closed fibre is the *same Z* with both actual maps,
and its native pulled line agrees via coherent composition, not
a new selected line or different coefficient field. -/
namespace BiranII.FormalBaseChangeSameSelectedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)))

theorem actual_formal_basechange_same_selected_closed_fibre
    {G E Z : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of A) ⟶ E)
    (s : Spec (CommRingCat.of k) ⟶ E) (hl : c ≫ l = s)
    (z : Z ⟶ G) (r : Z ⟶ Spec (CommRingCat.of k)) (hZ : IsPullback z r p s)
    [Flat p] [IsProper p] (M : G.Modules) :
    let _X := pullback p l
    let j := pullback.fst p l
    let pA := pullback.snd p l
    let i := pullback.fst pA c
    let b := pullback.snd pA c
    let I := i.ker
    Flat pA ∧ IsProper pA ∧
      ∃ e : Z ≅ pullback pA c,
        e.hom ≫ i ≫ j = z ∧ e.hom ≫ b = r ∧
        ∃ a : Z ≅ I.subscheme,
          a.hom ≫ I.subschemeι ≫ j = z ∧ a.hom ≫ I.subschemeι = e.hom ≫ i ∧
          Nonempty ((Scheme.Modules.pullback a.hom).obj ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback j).obj M)) ≅
            (Scheme.Modules.pullback z).obj M) := by
  intro X j pA i b I
  have hf : Flat pA := inferInstanceAs (Flat (pullback.snd p l))
  have hp : IsProper pA := inferInstanceAs (IsProper (pullback.snd p l))
  have hA : IsPullback j pA p l := IsPullback.of_hasPullback p l
  have hB : IsPullback i b pA c := IsPullback.of_hasPullback pA c
  have hC : IsPullback (i ≫ j) b p s := by
    rw [← hl]
    exact (hB.flip.paste_vert hA.flip).flip
  let v := hZ.isoPullback ≪≫ hC.isoPullback.symm
  have hv : v.hom ≫ i ≫ j = z := by
    change (hZ.isoPullback.hom ≫ hC.isoPullback.inv) ≫ (i ≫ j) = _
    rw [Category.assoc,hC.isoPullback_inv_fst,hZ.isoPullback_hom_fst]
  have hvb : v.hom ≫ b = r := by
    change (hZ.isoPullback.hom ≫ hC.isoPullback.inv) ≫ b = _
    rw [Category.assoc,hC.isoPullback_inv_snd,hZ.isoPullback_hom_snd]
  have hc : Function.Surjective (PowerSeries.constantCoeff : A →+* k) :=
    fun a => ⟨PowerSeries.C a,PowerSeries.constantCoeff_C a⟩
  let _ : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ hc
  let _ : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst pA c))
  have hk : i.ker = I.subschemeι.ker := (Scheme.IdealSheafData.ker_subschemeι I).symm
  let t := IsClosedImmersion.lift I.subschemeι i hk.ge
  have ht : t ≫ I.subschemeι = i := IsClosedImmersion.lift_fac I.subschemeι i hk.ge
  let _ : IsIso t := IsClosedImmersion.isIso_of_ker_eq i I.subschemeι t ht hk
  let a := v ≪≫ asIso t
  have ha : a.hom ≫ I.subschemeι = v.hom ≫ i := by
    change (v.hom ≫ t) ≫ I.subschemeι = _
    rw [Category.assoc,ht]
  have hz : a.hom ≫ I.subschemeι ≫ j = z := by
    rw [← Category.assoc,ha,Category.assoc]
    exact hv
  let e₁ := (Scheme.Modules.pullback a.hom).mapIso ((pullbackComp I.subschemeι j).app M)
  let e₂ := (pullbackComp a.hom (I.subschemeι ≫ j)).app M
  let e₃ := eqToIso (congrArg (fun q : Z ⟶ G => (Scheme.Modules.pullback q).obj M) hz)
  exact ⟨hf,hp,v,hv,hvb,a,hz,ha,⟨e₁ ≪≫ e₂ ≪≫ e₃⟩⟩
end
end BiranII.FormalBaseChangeSameSelectedFibre
