import EPIPaperICommonOverlapOrdersOnArcs

/-! I, §7.5. Recover the exact order of a point ideal on a normalization arc from jets of length two. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. An actual local equation of a point has order one in a Taylor parameter. -/
open IsLocalRing Coordinate Completion EPI.Incidence.Coble.TwistedNode Pole Coarse
variable {K : Type u} [Field K] {f : Spec (.of (PowerSeries K)) ⟶ X}
variable {R : Type u} [CommRing R] {t : R →+* PowerSeries K} {J : Ideal R}

/-- The second infinitesimal neighbourhood detects a local equation for
a reduced point. This only uses the surjectivity on jets of length two. -/
theorem first_order (p : OneJet J t) (z : R)
    (a : PowerSeries.constantCoeff (t z) = 0)
    (b : ∀ w : R, PowerSeries.constantCoeff (t w) = 0 → z ∣ w) :
    HasOrder (seriesIn K (t z)) 1 := by
  obtain ⟨w,h⟩ := p.onto 2 PowerSeries.X
  obtain ⟨s,e⟩ := equal_iff.mp h
  have k : t w = PowerSeries.X * (1 + PowerSeries.X * s) := by
    rw [sub_eq_iff_eq_add.mp e];ring
  obtain ⟨r,g⟩ := b w (by rw [k,map_mul,PowerSeries.constantCoeff_X,zero_mul])
  obtain ⟨v,i⟩ := PowerSeries.X_dvd_iff.mpr a
  have l : v * t r = 1 + PowerSeries.X * s := by
    apply mul_left_cancel₀ PowerSeries.X_ne_zero
    rw [← mul_assoc,← i,← map_mul,← g,k]
  have j : IsUnit (v * t r) := by
    rw [l,PowerSeries.isUnit_iff_constantCoeff,map_add,map_one,map_mul,
      PowerSeries.constantCoeff_X,zero_mul,add_zero]
    exact isUnit_one
  have d : IsUnit v := isUnit_of_dvd_unit (dvd_mul_right _ _) j
  refine ⟨d.unit,?_⟩
  rw [i,d.unit_spec,map_mul,zpow_one,mul_comm]
end

section
/-! I, §7.5. Every generator of the point ideal reads as a parameter times a unit. -/
open IsLocalRing Coordinate Completion EPI.Incidence.Coble.TwistedNode Pole Coarse
variable {K : Type u} [Field K] {f : Spec (.of (PowerSeries K)) ⟶ X}
variable {p : Spec (.of K) ⟶ X} [QuasiCompact p]

theorem point_sections (e : center K ≫ f = p)
    (a : IsAffineOpen V) (v : f (closedPoint (PowerSeries K)) ∈ V)
    (r : Γ(X,V)) : r ∈ p.ker.sections V ↔
      PowerSeries.constantCoeff (Completion.read f v r) = 0 := by
  have h : p (closedPoint K) ∈ V := by rwa [← arc_point e]
  have b := Completion.inside p h
  rw [at_center e v r b,p.ker.sections_eq_ideal ⟨V,a⟩,evaluate_kernel p b a,
    RingHom.mem_ker]
  rfl

theorem point_order (e : center K ≫ f = p) (t : parameter f)
    (a : IsAffineOpen V) (v : f (closedPoint (PowerSeries K)) ∈ V)
    (x : IsClosed ({p (closedPoint K)} : Set X))
    (m : LineFrame p.ker.sheaf V) :
    HasOrder (seriesIn K (Completion.read f v (p.ker.sheafι.app V m.section₀))) 1 := by
  rw [← arc_point e] at x
  apply first_order (t.read_on a v x)
  · exact (point_sections e a v _).mp (p.ker.sheafι_app_mem V m.section₀)
  intro r h
  have g := (point_sections e a v r).mpr h
  obtain ⟨b,w⟩ := m.at_self.surjective (p.ker.sectionMk r g)
  refine ⟨b,?_⟩
  refine Eq.trans ?_ (mul_comm b (show Γ(X,V) from p.ker.sheafι.app V m.section₀))
  exact ((p.ker.sheafι.app_smul _ _).symm.trans
    ((congrArg (p.ker.sheafι.app V) w).trans (p.ker.sheafι_app_sectionMk r g))).symm
end

section
/-! I, §7.5. Order minus one of the ordinary unit as a rational section of the point ideal. -/
open IsLocalRing Coordinate Completion EPI.Incidence.Coble.TwistedNode Pole Coarse
variable {K : Type u} [Field K] {f : Spec (.of (PowerSeries K)) ⟶ X}
variable {I : X.IdealSheafData}

theorem ideal_ratio (m : LineFrame I.sheaf V)
    (v : f (closedPoint (PowerSeries K)) ∈ V)
    (g : genericArc f (closedPoint (LaurentSeries K)) ∈ I.support.compl) :
    ratioAt (genericArc f) m (idealGenerator I) (generic_in f v) g =
      seriesIn K (Completion.read f v (I.sheafι.app V m.section₀)) := by
  let W := V ⊓ I.support.compl
  let j : W ⟶ V := homOfLE inf_le_left
  let i : W ⟶ I.support.compl := homOfLE inf_le_right
  have w : genericArc f (closedPoint (LaurentSeries K)) ∈ W := ⟨generic_in f v,g⟩
  let r : Γ(X,V) := I.sheafι.app V m.section₀
  have d : gen m j.le = baseMap j r • gen (idealGenerator I) i.le :=
    (idealGenerator_res i (gen m j.le)).trans
      (congrArg (fun x : Γ(X,W) => x • gen (idealGenerator I) i.le)
        (Hom.naturality_apply I.sheafι j m.section₀))
  exact (ratioAt_eq _ _ _ _ _ j.le i.le w d).trans ((Coordinate.read_res j w r).trans
    (Completion.read_base f (seriesIn K) v (generic_in f v) r))

theorem ArcOrder.ideal {p : Spec (.of K) ⟶ X} [QuasiCompact p]
    (e : center K ≫ f = p) (t : parameter f)
    (x : IsClosed ({p (closedPoint K)} : Set X)) (b : p.ker.IsEffectiveCartier)
    (g : genericArc f (closedPoint (LaurentSeries K)) ∈ p.ker.support.compl) :
    ArcOrder f (idealGenerator p.ker) (-1) := by
  obtain ⟨V,a,v,_,⟨y⟩⟩ := line_affine b.toInvertibleSheaf
    (show f (closedPoint (PowerSeries K)) ∈ (⊤ : X.Opens) from True.intro)
  let m : LineFrame p.ker.sheaf V := y.via (eqToIso b.toInvertibleSheaf_obj)
  refine ⟨g,V,v,m,?_⟩
  have d := point_order e t a v x m
  rw [← ideal_ratio m v g] at d
  have u := ratioAt_mul (genericArc f) m (idealGenerator _) m (generic_in f v) g
    (generic_in f v)
  have s : ratioAt (genericArc f) m m (generic_in f v) (generic_in f v) = 1 := by
    rw [ratioAt_on _ _ _ _ _ le_rfl le_rfl (generic_in f v),factorOn_self,map_one]
  rw [s] at u
  rw [← inv_eq_of_mul_eq_one_right u.symm]
  exact d.inv
end

end
end EPI.FastChain.Overlap
