import BiranIINativeSchemeIsoPullbackCohomology

/-! One base-change computation for both ends of an arbitrary trait.
Neither finiteness nor vanishing enters the change of presentation. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSchemeIsoPullbackCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [CommRing k]

theorem chosen_fiber_rank {Z G E A : Scheme.{u}} (p : G ⟶ E) (l : A ⟶ E)
    (s : Spec (.of k) ⟶ A) (v : Z ⟶ G) (r : Z ⟶ Spec (.of k))
    (H : IsPullback v r p (s ≫ l)) (M : G.Modules) (N : Z.Modules)
    (eN : N ≅ (Scheme.Modules.pullback v).obj M) :
    let j := Limits.pullback.fst p l
    let a := Limits.pullback.snd p l
    let i := Limits.pullback.fst a s
    let _ : Z.Over (Spec (.of k)) := ⟨r⟩
    let _ : (Limits.pullback a s).Over (Spec (.of k)) := ⟨Limits.pullback.snd a s⟩
    ∀ n : ℕ, Module.finrank k
        (Cohomology ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback j).obj M)) n) =
      Module.finrank k (Cohomology N n) := by
  intro j a i oZ oX n
  let _ : Z.Over (Spec (.of k)) := oZ
  let _ : (Limits.pullback a s).Over (Spec (.of k)) := oX
  have U : IsPullback (i ≫ j) (Limits.pullback.snd a s) p (s ≫ l) :=
    ((IsPullback.of_hasPullback a s).flip.paste_vert (IsPullback.of_hasPullback p l).flip).flip
  let e := U.isoPullback ≪≫ H.isoPullback.symm
  have hv : e.hom ≫ v = i ≫ j := by
    change (U.isoPullback.hom ≫ H.isoPullback.inv) ≫ v = _
    rw [Category.assoc,H.isoPullback_inv_fst,U.isoPullback_hom_fst]
  have hr : e.hom ≫ r = Limits.pullback.snd a s := by
    change (U.isoPullback.hom ≫ H.isoPullback.inv) ≫ r = _
    rw [Category.assoc,H.isoPullback_inv_snd,U.isoPullback_hom_snd]
  let _ : e.hom.IsOver (Spec (.of k)) := ⟨hr⟩
  let q := (pullbackComp i j).app M ≪≫ (pullbackCongr hv.symm).app M ≪≫
    ((pullbackComp e.hom v).app M).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso eN.symm
  exact (nativeSchemeIsoPullbackCohomologyEquiv k e N _ q n).finrank_eq

end
end BiranII.ExplicitProjectivity
