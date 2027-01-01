import EPIPaperICommonWindowAutomaticHypotheses
import EPIPaperICommonFastRankComplement093
import EPIPaperICommonTopExpand

/-! I, §6. Clear the full quotient on the strict curve without requiring global plane lifts. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Surjectivity from the plane at each ordinary point of the strict curve. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open TopologicalSpace Lift IsLocalRing
open EPI.Incidence.Coble.SectionCurve
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}

theorem down_on_stalks {W : Ten → Fin 2 → K} {x : Surface W}
    (h : x ∈ BlowCenter.down W ⁻¹ᵁ outside W) : IsIso ((BlowCenter.down W).stalkMap x) := by
  rw [← plain_range] at h
  obtain ⟨y,rfl⟩ := (show x ∈ Set.range (plain W) from h)
  have a : IsIso ((plain W ≫ BlowCenter.down W).stalkMap y) := by
    rw [plain_down]
    infer_instance
  let : IsIso ((BlowCenter.down W).stalkMap (plain W y) ≫ (plain W).stalkMap y) :=
    (congrArg (fun z => IsIso z) (Scheme.Hom.stalkMap_comp (plain W) (BlowCenter.down W) y)).mp a
  exact IsIso.of_isIso_comp_right ((BlowCenter.down W).stalkMap (plain W y)) ((plain W).stalkMap y)

theorem MarkedRows.stalk_surjective (A : MarkedRows v f s) {x : A.C.ideal.subscheme}
    (h : A.C.ideal.subschemeι x ∈ ordinaryChart v) :
    Function.Surjective ((centralProjection A.C).stalkMap x) := by
  have := down_on_stalks h.2
  unfold centralProjection
  rw [Scheme.Hom.stalkMap_comp]
  exact (A.C.ideal.subschemeι.stalkMap_surjective x).comp
    (ConcreteCategory.bijective_of_isIso
      ((BlowCenter.down (Hartogs.coordinates v)).stalkMap (A.C.ideal.subschemeι x))).surjective
end

section
/-! A local quotient clears on the whole affine chart by integrality. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open TopologicalSpace Lift IsLocalRing
open EPI.Incidence.Coble.SectionCurve
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}

theorem germ_atOpen (p : X ⟶ Y) (h : U ≤ p ⁻¹ᵁ V) (x : U) (f : Γ(Y,V)) :
    X.presheaf.germ U x x.property (atOpen p h f) =
      p.stalkMap x (Y.presheaf.germ V (p x) (h x.property) f) := by
  exact (X.presheaf.germ_res_apply (homOfLE h) x x.property (p.app V f)).trans
    (p.germ_stalkMap_apply V x (h x.property) f).symm

/-- Clear one denominator without shrinking the chart. Its germ at
the chosen point is a unit, so it is nonzero in the section ring. -/
theorem clear_local [IsIntegral X] (p : X ⟶ Y) (h : U ≤ p ⁻¹ᵁ V)
    (d : IsAffineOpen V) (x : U) (r : Function.Surjective (p.stalkMap x))
    (f : Γ(X,U)) :
    ∃ a b : Γ(Y,V), atOpen p h b ≠ 0 ∧ f * atOpen p h b = atOpen p h a := by
  let y : V := ⟨p x, h x.property⟩
  let := Y.presheaf.algebra_section_stalk y
  have := d.isLocalization_stalk y
  obtain ⟨s,e⟩ := r (X.presheaf.germ U x x.property f)
  obtain ⟨⟨a,b⟩,t⟩ := IsLocalization.surj (d.primeIdealOf y).asIdeal.primeCompl s
  refine ⟨a,b,?_,?_⟩
  · intro z
    have u := (IsLocalization.map_units (Y.presheaf.stalk y) b).map (p.stalkMap x).hom
    apply u.ne_zero
    exact (germ_atOpen p h x b).symm.trans (by rw [z,map_zero])
  apply germ_injective_of_isIntegral X x x.property
  rw [map_mul,germ_atOpen,germ_atOpen,← e,← map_mul]
  exact congrArg (p.stalkMap x) t
end

section
/-! The local highest coefficient detects every section of the last quotient. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open TopologicalSpace Lift IsLocalRing
open EPI.Incidence.Coble.SectionCurve
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
open EPI.NativeSymmetricLineSheaf TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] openAlgebra globalSectionsBaseModule
variable [X.Over (Spec (.of K))] [IsIntegral X] {M L : InvertibleSheaf X}

theorem readTop_injective (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (w : LineFrame M.obj U) (h : IsAffineOpen U) (l : LineFrame L.obj U)
    (m : ℕ) (n : Nonempty U) : Function.Injective (readTop K w h l m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  let y := (symPow M.obj m ⊗ L.obj).presheaf.map U.leTop.op x
  change topCoord w h l m y = 0 at e
  obtain ⟨t,f⟩ := top_expand w h l y
  apply line_detects (topLine M L m) U.leTop n
  rw [e,zero_smul] at f
  exact f.trans (map_zero ((symPow M.obj m ⊗ L.obj).presheaf.map U.leTop.op).hom).symm
end

section
/-! A finite family can be tested by polynomial numerators. -/
variable {k F B C : Type*} [Field k] [AddCommGroup F] [Module k F]
  [FiniteDimensional k F] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C] [IsDomain C]

/-- A common denominator for a finite-dimensional family, with a
linear, injective numerator map. -/
theorem clear_family (i : B →ₐ[k] C)
    (d : ∀ x : C, ∃ a b : B, i b ≠ 0 ∧ x * i b = i a)
    (r : F →ₗ[k] C) (e : Function.Injective r) :
    ∃ (q : B) (j : F →ₗ[k] B), i q ≠ 0 ∧ Function.Injective j ∧
      ∀ x, i (j x) = i q * r x := by
  classical
  let b := Module.finBasis k F
  choose a c n h using fun u => d (r (b u))
  let q := ∏ u, c u
  let j := b.constr k fun u => a u * ∏ v ∈ Finset.univ.erase u, c v
  have z : i q ≠ 0 := by
    unfold q
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun u _ => n u)
  have t : i.toLinearMap.comp j = (LinearMap.mulLeft k (i q)).comp r := by
    apply b.ext
    intro u
    change i (j (b u)) = i q * r (b u)
    unfold j q
    rw [Basis.constr_basis,map_mul,← h, mul_assoc,← map_mul,
      Finset.mul_prod_erase _ _ (Finset.mem_univ u),mul_comm]
  have a (x : F) : i (j x) = i q * r x := LinearMap.congr_fun t x
  exact ⟨q,j,z,fun x y f => e (mul_left_cancel₀ z (by rw [← a,← a,f])),a⟩
end

section
/-! Read all sections on a single ordinary chart by polynomial numerators. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open TopologicalSpace Lift IsLocalRing
open EPI.Incidence.Coble.SectionCurve
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
open EPI.NativeSymmetricLineSheaf TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] openAlgebra globalSectionsBaseModule
variable {W : A.C.ideal.subscheme.Opens} {F : Type u} [AddCommGroup F] [Module K F]
  [FiniteDimensional K F]

theorem MarkedRows.PointedFast.numerators (b : A.PointedFast Q) (hQ : b.atPole W)
    (k : W ≤ A.C.ideal.subschemeι ⁻¹ᵁ ordinaryChart v)
    (r : F →ₗ[K] Γ(A.C.ideal.subscheme,W)) (e : Function.Injective r) :
    ∃ (q : Coord f) (j : F →ₗ[K] Coord f), Function.Injective j ∧
      ∀ (Q' : Fin 2 → K) (b' : A.PointedFast Q') (h : b'.atPole W) x,
        b'.ρ (j x) = b'.ρ q * b'.germ.read h (r x) := by
  let _ := A.integralF
  let _ := Disk.curve_proper A.C
  have : QuasiSeparatedSpace A.C.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.C.ideal.subscheme ↘ Spec (.of K))
  have : Nonempty W := ⟨⟨_,hQ⟩⟩
  let p := centralProjection A.C
  have h : W ≤ p ⁻¹ᵁ face K 0 := k.trans (A.C.ideal.subschemeι.preimage_mono inf_le_left)
  obtain ⟨ψ,c,t⟩ := read_curve b.germ hQ p h b.ρ b.plane
  let i : Coord f →ₐ[K] Γ(A.C.ideal.subscheme,W) :=
    { toRingHom := ψ
      commutes' := fun x => b.germ.injective hQ
        ((c _).trans ((b.ρ.commutes x).trans (b.germ.constant hQ x).symm)) }
  have l (y : Γ(A.C.ideal.subscheme,W)) :
      ∃ a d : Coord f, i d ≠ 0 ∧ y * i d = i a := by
    obtain ⟨a,d,n,u⟩ := clear_local p h (plane_affine K) ⟨_,hQ⟩
      (A.stalk_surjective (k hQ)) y
    have g (w : Γ(ProjectiveMarks.Plane K,face K 0)) :
        i (res f ((Hartogs.planeRing K).symm w)) = atOpen p h w := by
      refine (t _).trans ?_
      change atOpen p h (Hartogs.planeRing K ((Hartogs.planeRing K).symm w)) = _
      rw [RingEquiv.apply_symm_apply]
    exact ⟨res f ((Hartogs.planeRing K).symm a),res f ((Hartogs.planeRing K).symm d),
      by rw [g];exact n,by rw [g,g];exact u⟩
  obtain ⟨q,j,_,a,d⟩ := clear_family i l r e
  refine ⟨q,j,a,?_⟩
  intro Q' b' h' x
  have u (w : Coord f) : b'.germ.read h' (i w) = b'.ρ w := by
    obtain ⟨m,rfl⟩ := Ideal.Quotient.mk_surjective w
    exact (congrArg (b'.germ.read h') (t m)).trans (read_affine b'.germ h' p h b'.ρ b'.plane m)
  rw [← u,← u,d,map_mul]
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
