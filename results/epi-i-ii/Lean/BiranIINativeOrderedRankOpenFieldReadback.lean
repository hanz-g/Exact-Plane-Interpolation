import BiranIINativeOrderedAffineParameterOpen
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Field-valued points of the actual principal rank-open in the actual
original ordered Cartesian power. A point belongs to the image exactly
when its same labelled chart maps come from the original algebra
parameters on which the selected minor is nonzero. -/
namespace BiranII.NativeOrderedRankOpenFieldReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeOrderedSchemePower BiranII.NativeAffineParameterSchemeProduct
open BiranII.NativeAffineMarkParameterRing BiranII.NativeOrderedAffineParameterOpen
open scoped AlgebraicGeometry
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_ordered_rank_open_field_readback {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) {n : ℕ}
    (A : Fin n → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (e : orderedParameterScheme A ≅ (orderedChartOpen p A v).toScheme)
    (heG : (e.hom ≫ (orderedChartOpen p A v).ι) ≫ orderedGround p n = orderedParameterGround A)
    (heP : ∀ i, (e.hom ≫ (orderedChartOpen p A v).ι) ≫ orderedProjection p n i =
      orderedParameterProjection A i ≫ v i)
    (δ : orderedParameterRing A)
    (t : Spec (CommRingCat.of F) ⟶ orderedPower p n)
    (ht : t ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (x : Spec (CommRingCat.of F)) :
    let D : (orderedParameterScheme A).Opens := PrimeSpectrum.basicOpen δ
    t x ∈ Set.range (D.ι ≫ e.hom ≫ (orderedChartOpen p A v).ι) ↔
      ∃ q : ∀ i, A i →ₐ[k] F, orderedParameterPoint A q δ ≠ 0 ∧
        ∀ i, t ≫ orderedProjection p n i = Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v i := by
  let U := orderedChartOpen p A v
  let D : (orderedParameterScheme A).Opens := PrimeSpectrum.basicOpen δ
  let j : D.toScheme ⟶ orderedPower p n := D.ι ≫ e.hom ≫ U.ι
  change t x ∈ Set.range j ↔ _
  constructor
  · intro hx
    let _ : IsOpenImmersion j := by
      dsimp only [j]
      infer_instance
    have hRange : Set.range t ⊆ Set.range j := by
      rintro _ ⟨y,rfl⟩
      exact (Subsingleton.elim x y) ▸ hx
    let a : Spec (CommRingCat.of F) ⟶ D.toScheme := IsOpenImmersion.lift j t hRange
    have ha : a ≫ j = t := IsOpenImmersion.lift_fac j t hRange
    obtain ⟨ρ,hρ⟩ := Spec.map_surjective (a ≫ D.ι)
    have hr : Spec.map ρ ≫ orderedParameterGround A =
        Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
      rw [hρ]
      calc
        (a ≫ D.ι) ≫ orderedParameterGround A =
          (a ≫ D.ι) ≫ ((e.hom ≫ U.ι) ≫ orderedGround p n) := by rw [heG]
        _ = (a ≫ j) ≫ orderedGround p n := by simp only [j,Category.assoc]
        _ = _ := by rw [ha,ht]
    change Spec.map ρ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (orderedParameterRing A))) =
      Spec.map (CommRingCat.ofHom (algebraMap k F)) at hr
    rw [← Spec.map_comp, Spec.map_injective.eq_iff] at hr
    let Q : orderedParameterRing A →ₐ[k] F :=
      { toRingHom := ρ.hom
        commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hr) c }
    let q (i : Fin n) := Q.comp (orderedParameterInclusion A i)
    have hQ : Q = orderedParameterPoint A q := orderedParameterPoint_unique A q Q (fun _ _ => rfl)
    have hd : (Spec.map ρ) x ∈ D := by
      rw [hρ]
      exact (a x).property
    have hQδ : Q δ ≠ 0 := by
      intro hzero
      apply (PrimeSpectrum.mem_basicOpen δ ((Spec.map ρ) x)).1 hd
      change ρ.hom δ ∈ (x : PrimeSpectrum F).asIdeal
      change Q δ ∈ (x : PrimeSpectrum F).asIdeal
      rw [hzero]
      exact Ideal.zero_mem _
    refine ⟨q,hQ ▸ hQδ,?_⟩
    intro i
    calc
      t ≫ orderedProjection p n i = (a ≫ j) ≫ orderedProjection p n i := by rw [ha]
      _ = (a ≫ D.ι) ≫ ((e.hom ≫ U.ι) ≫ orderedProjection p n i) := by
        simp only [j,Category.assoc]
      _ = (a ≫ D.ι) ≫ (orderedParameterProjection A i ≫ v i) :=
        congrArg (fun b : orderedParameterScheme A ⟶ X => (a ≫ D.ι) ≫ b) (heP i)
      _ = ((a ≫ D.ι) ≫ orderedParameterProjection A i) ≫ v i :=
        (Category.assoc (a ≫ D.ι) (orderedParameterProjection A i) (v i)).symm
      _ = Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v i := by
        have hρ' : (Spec.map ρ : Spec (CommRingCat.of F) ⟶ orderedParameterScheme A) =
            a ≫ D.ι := hρ
        have hproj :
            (Spec.map ρ : Spec (CommRingCat.of F) ⟶ orderedParameterScheme A) ≫
              orderedParameterProjection A i = Spec.map (CommRingCat.ofHom (q i).toRingHom) :=
          (Spec.map_comp (CommRingCat.ofHom (orderedParameterInclusion A i).toRingHom) ρ).symm
        exact (congrArg
          (fun b : Spec (CommRingCat.of F) ⟶ orderedParameterScheme A =>
            (b ≫ orderedParameterProjection A i) ≫ v i) hρ'.symm).trans
          (congrArg (fun b : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (A i)) =>
            b ≫ v i) hproj)
  · rintro ⟨q,hδ,hq⟩
    let Q := orderedParameterPoint A q
    let r : Spec (CommRingCat.of F) ⟶ orderedParameterScheme A :=
      Spec.map (CommRingCat.ofHom Q.toRingHom)
    have hrG : r ≫ orderedParameterGround A = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
      have h :
          CommRingCat.ofHom (algebraMap k (orderedParameterRing A)) ≫
            CommRingCat.ofHom Q.toRingHom = CommRingCat.ofHom (algebraMap k F) := by
        apply CommRingCat.hom_ext
        exact RingHom.ext (fun c => Q.commutes c)
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap k (orderedParameterRing A)))
        (CommRingCat.ofHom Q.toRingHom)).symm.trans (congrArg (fun z => Spec.map z) h)
    have hrP (i : Fin n) :
        r ≫ orderedParameterProjection A i = Spec.map (CommRingCat.ofHom (q i).toRingHom) := by
      have h :
          CommRingCat.ofHom (orderedParameterInclusion A i).toRingHom ≫
            CommRingCat.ofHom Q.toRingHom = CommRingCat.ofHom (q i).toRingHom := by
        apply CommRingCat.hom_ext
        exact RingHom.ext (orderedParameterPoint_inclusion A q i)
      exact (Spec.map_comp (CommRingCat.ofHom (orderedParameterInclusion A i).toRingHom)
        (CommRingCat.ofHom Q.toRingHom)).symm.trans (congrArg (fun z => Spec.map z) h)
    let z : Spec (CommRingCat.of F) ⟶ orderedPower p n := r ≫ e.hom ≫ U.ι
    have hzG : z ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
      calc
        z ≫ orderedGround p n = r ≫ ((e.hom ≫ U.ι) ≫ orderedGround p n) := by
          simp only [z,Category.assoc]
        _ = r ≫ orderedParameterGround A :=
          congrArg (fun b : orderedParameterScheme A ⟶ Spec (CommRingCat.of k) => r ≫ b) heG
        _ = _ := hrG
    have hzP (i : Fin n) : z ≫ orderedProjection p n i = t ≫ orderedProjection p n i := by
      calc
        z ≫ orderedProjection p n i = r ≫ ((e.hom ≫ U.ι) ≫ orderedProjection p n i) := by
          simp only [z,Category.assoc]
        _ = r ≫ (orderedParameterProjection A i ≫ v i) :=
          congrArg (fun b : orderedParameterScheme A ⟶ X => r ≫ b) (heP i)
        _ = (r ≫ orderedParameterProjection A i) ≫ v i :=
          (Category.assoc r (orderedParameterProjection A i) (v i)).symm
        _ = _ := (congrArg (fun a => a ≫ v i) (hrP i)).trans (hq i).symm
    obtain ⟨_,_,huniq⟩ := actual_orderedPower_product p n
      (Spec.map (CommRingCat.ofHom (algebraMap k F))) (fun i => t ≫ orderedProjection p n i)
      (by intro i; rw [Category.assoc,orderedProjection_ground,ht])
    have hzt : z = t := (huniq z ⟨hzG,hzP⟩).trans (huniq t ⟨ht,fun _ => rfl⟩).symm
    have hd : r x ∈ D := by
      apply (PrimeSpectrum.mem_basicOpen δ _).2
      change Q δ ∉ (x : PrimeSpectrum F).asIdeal
      have hx : x = (⊥ : PrimeSpectrum F) := Subsingleton.elim _ _
      rw [hx,PrimeSpectrum.asIdeal_bot]
      exact fun h => hδ (Ideal.mem_bot.mp h)
    refine ⟨⟨r x,hd⟩,?_⟩
    exact congrArg (fun f : Spec (CommRingCat.of F) ⟶ orderedPower p n => f x) hzt

end
end BiranII.NativeOrderedRankOpenFieldReadback
