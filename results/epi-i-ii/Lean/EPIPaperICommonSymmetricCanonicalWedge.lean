import EPIPaperICommonApplicationFixedPoleTwoMotions

/-! Alternating quotients of a rank-two extension, with the original target line and exact direction -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
variable {M : InvertibleSheaf X} {i : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : i ≫ q = 0}

section
/-! Clearing the quotient line in the alternating product of two sections -/
theorem check_on_line {D E : X.Modules} (M : InvertibleSheaf X) {f g : D ⟶ E}
    (h : ∀ (O : X.Opens) (_ : LineFrame M.obj O) (v : Γ(D,O)),
      f.app O v = g.app O v) : f = g := by
  apply TauCeti.SheafOfModules.hom_ext_of_isBasis (line_basis M)
  exact fun b => h b.dom b.frame

theorem swap_line (e : LineFrame T U) (a b : Γ(T,U)) :
    tmulRight T (L:=T) b a = tmulRight T (L:=T) a b := by
  obtain ⟨r,hr⟩ := e.at_self.2 a
  obtain ⟨s,hs⟩ := e.at_self.2 b
  change r • e.section₀ = a at hr
  change s • e.section₀ = b at hs
  rw [← hr,← hs,tmulRight_smul,tmulRight_smul,_root_.map_smul,_root_.map_smul,smul_comm]

theorem left_unit_one (x : Γ(T,U)) :
    (λ_ T).inv.app U x = tmulRight (𝟙_ X.Modules) (L:=T) x (1 : Γ(X,U)) := by
  apply (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor U).map_mono (λ_ T).hom)
  change (λ_ T).hom.app U ((λ_ T).inv.app U x) = (λ_ T).hom.app U _
  rw [← ConcreteCategory.comp_apply,← Hom.comp_app,Iso.inv_hom_id]
  exact ((leftUnitor_hom_app_tmulRight (L:=T) (1 : Γ(X,U)) x).trans (one_smul _ _)).symm

def exteriorNumerator (q : V ⟶ T) (a : 𝟙_ X.Modules ⟶ V) : V ⟶ V ⊗ T :=
  ((ρ_ V).inv ≫ V ◁ (a ≫ q)) - (q ≫ (λ_ T).inv ≫ a ▷ T)

theorem numerator_value (q : V ⟶ T) (a : 𝟙_ X.Modules ⟶ V) (v : Γ(V,U)) :
    (exteriorNumerator q a).app U v =
      tmulRight V (L:=T) (q.app U (a.app U (1 : Γ(X,U)))) v -
      tmulRight V (L:=T) (q.app U v) (a.app U (1 : Γ(X,U))) := by
  rw [exteriorNumerator,Hom.sub_app]
  change (V ◁ (a ≫ q)).app U ((ρ_ V).inv.app U v) -
    (a ▷ T).app U ((λ_ T).inv.app U (q.app U v)) = _
  rw [rightUnitor_inv_app_eq_tmulRight,left_unit_one]
  exact congrArg₂ (· - ·)
    (whiskerLeft_app_tmulRight V (a ≫ q) (U:=U) (1 : Γ(X,U)) v)
    (whiskerRight_app_tmulRight (𝟙_ X.Modules) a (q.app U v) (1 : Γ(X,U)))

theorem numerator_zero (q : V ⟶ M.obj) (a : 𝟙_ X.Modules ⟶ V) :
    exteriorNumerator q a ≫ q ▷ M.obj = 0 := by
  apply check_on_line M
  intro O e v
  change (q ▷ M.obj).app O ((exteriorNumerator q a).app O v) = 0
  rw [numerator_value,map_sub,whiskerRight_app_tmulRight,whiskerRight_app_tmulRight,
    sub_eq_zero]
  exact swap_line e _ _
end

section
/-! A canonical quotient for any vector in an extension by the trivial line -/
theorem wedge_exists (d : (ShortComplex.mk _ _ z).ShortExact)
    (a : 𝟙_ X.Modules ⟶ V) :
    ∃ π : V ⟶ M.obj, π ≫ (λ_ M.obj).inv ≫ i ▷ M.obj = exteriorNumerator q a := by
  have : (tensorRight M.obj).IsEquivalence := by
    rw [← M.tensorRightDualEquivalence_inverse]
    infer_instance
  have b := d.map_of_exact (tensorRight M.obj)
  obtain ⟨π,r⟩ := KernelFork.IsLimit.lift' b.fIsKernel
    (exteriorNumerator q a) (numerator_zero q a)
  exact ⟨π ≫ (λ_ M.obj).hom,by rw [Category.assoc,Iso.hom_inv_id_assoc]; exact r⟩

def wedgeInRow (d : (ShortComplex.mk _ _ z).ShortExact) (a : 𝟙_ X.Modules ⟶ V) :
    V ⟶ M.obj := (wedge_exists d a).choose

theorem wedge_tensor (d : (ShortComplex.mk _ _ z).ShortExact)
    (a : 𝟙_ X.Modules ⟶ V) (v : Γ(V,U)) :
    tmulRight V (L:=M.obj) ((wedgeInRow d a).app U v) (i.app U (1 : Γ(X,U))) =
      tmulRight V (L:=M.obj) (q.app U (a.app U (1 : Γ(X,U)))) v -
      tmulRight V (L:=M.obj) (q.app U v) (a.app U (1 : Γ(X,U))) := by
  have b := (wedge_exists d a).choose_spec
  refine Eq.trans ?_ ((congrArg (fun g : V ⟶ V ⊗ M.obj => g.app U v) b).trans
    (numerator_value q a v))
  let x := (wedgeInRow d a).app U v
  change _ = (i ▷ M.obj).app U ((λ_ M.obj).inv.app U x)
  rw [left_unit_one]
  exact (whiskerRight_app_tmulRight (𝟙_ X.Modules) i x (1 : Γ(X,U))).symm

theorem tensor_coordinate (e : LineFrame T U) (x : Γ(T,U)) (v : Γ(V,U)) :
    tmulRight V (L:=T) x v = twistFrame V e (e.synthesis.symm x • v) := by
  have a : e.synthesis.symm x • e.section₀ = x := e.synthesis.apply_symm_apply x
  exact (congrArg (fun w => tmulRight V (L:=T) w v) a.symm).trans
    ((tmulRight_smul V (U:=U) _ _ _).trans ((_root_.map_smul (twistFrame V e) _ _).symm))

theorem wedge_in_coordinates (d : (ShortComplex.mk _ _ z).ShortExact)
    (a : 𝟙_ X.Modules ⟶ V) (e : LineFrame M.obj U) (v : Γ(V,U)) :
    e.synthesis.symm ((wedgeInRow d a).app U v) • i.app U (1 : Γ(X,U)) =
      e.synthesis.symm (q.app U (a.app U (1 : Γ(X,U)))) • v -
      e.synthesis.symm (q.app U v) • a.app U (1 : Γ(X,U)) := by
  apply (twistFrame V e).injective
  rw [map_sub,← tensor_coordinate,← tensor_coordinate,← tensor_coordinate]
  exact wedge_tensor d a v
end

section
/-! An alternating form in a rank two frame and its unit value in any other frame -/
variable {R : Type u} [CommRing R] {H : ModuleCat.{u} R}
  (b : Module.Basis Bool R H)

def areaForm : H →ₗ[R] H →ₗ[R] R :=
  (LinearMap.mul R R).compl₁₂ (b.coord false) (b.coord true) -
    (LinearMap.mul R R).compl₁₂ (b.coord true) (b.coord false)

theorem area_value (x y : H) : areaForm b x y =
    b.repr x false * b.repr y true - b.repr x true * b.repr y false := rfl

theorem area_zero (x : H) : areaForm b x x = 0 := by rw [area_value,mul_comm,sub_self]

theorem area_at_frame : areaForm b (b false) (b true) = 1 := by
  simp [area_value]

theorem area_change (c : Module.Basis Bool R H) (x y : H) :
    areaForm b x y = areaForm c x y * areaForm b (c false) (c true) := by
  have t : areaForm b (c true) (c false) = -areaForm b (c false) (c true) := by
    rw [area_value,area_value]
    ring
  rw [area_value c]
  conv_lhs => rw [pair_split c x,pair_split c y]
  simp only [map_add,LinearMap.add_apply,_root_.map_smul,LinearMap.smul_apply,smul_eq_mul,
    area_zero,t]
  ring

theorem area_unit (c : Module.Basis Bool R H) : IsUnit (areaForm b (c false) (c true)) :=
  IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans
    ((area_change b c (b false) (b true)).symm.trans (area_at_frame b)))

theorem coord_zero_area (x y : H) :
    b.repr (b.repr y true • x - b.repr x true • y) false = areaForm b x y := by
  simp only [map_sub,_root_.map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,area_value]
  rw [mul_comm (b.repr y true)]
end

section
/-! A coordinate proof that the alternating functional of a primitive vector is an exact projection -/
variable {R : Type u} [CommRing R] {H : ModuleCat.{u} R}
  (b : Module.Basis Bool R H)

theorem area_projection (c : Module.Basis Bool R H) :
    Function.Surjective (fun x => areaForm b x (c false)) ∧
    ∀ x, areaForm b x (c false) = 0 → ∃ r : R, r • c false = x := by
  have d := area_unit b c
  have f (x : H) : areaForm b x (c false) =
      -(c.repr x true) * areaForm b (c false) (c true) := by
    rw [area_change b c x (c false)]
    simp [area_value]
  constructor
  · intro y
    obtain ⟨z,hz⟩ := d.exists_left_inv
    refine ⟨(-(y*z)) • c true,?_⟩
    change areaForm b _ _ = _
    rw [f]
    simp [mul_assoc,hz]
  · intro x hx
    rw [f,d.mul_left_eq_zero,neg_eq_zero] at hx
    exact ⟨_,(by simpa [hx] using (pair_split c x).symm :
      c.repr x false • c false = x)⟩
end

section
/-! The canonical quotient is the frame determinant with a fixed orientation -/
variable (d : (ShortComplex.mk _ _ z).ShortExact)
  {e : LineFrame M.obj U} {b : Pair V U}
  (h : Adapted i q (unitFrame U) b) (w : q.app U (b true) = e.section₀)

include h w z in
theorem adapted_last (v : Γ(V,U)) :
    e.synthesis.symm (q.app U v) = b.repr v true := by
  have l : q.app U (b false) = 0 := by
    rw [← h.includes,← ConcreteCategory.comp_apply,← Hom.comp_app,z]
    rfl
  apply e.synthesis.injective
  rw [LinearEquiv.apply_symm_apply]
  let Q := ((sectionsFunctor U).map q).hom
  change Q v = b.repr v true • e.section₀
  change Q (b false) = 0 at l
  change Q (b true) = e.section₀ at w
  conv_lhs => rw [pair_split b v]
  rw [map_add,_root_.map_smul,_root_.map_smul,l,w,smul_zero,zero_add]
  rfl

include h w d in
theorem wedge_value (a : 𝟙_ X.Modules ⟶ V) (v : Γ(V,U)) :
    e.synthesis.symm ((wedgeInRow d a).app U v) =
      areaForm b v (a.app U (1 : Γ(X,U))) := by
  have p := wedge_in_coordinates d a e v
  have k : i.app U (1 : Γ(X,U)) = b false := h.includes
  rw [k,adapted_last (z:=z) h w,adapted_last (z:=z) h w] at p
  apply Eq.trans _ (coord_zero_area b _ _)
  refine Eq.trans ?_ (congrArg (b.coord false) p)
  refine Eq.trans ?_ (_root_.map_smul (b.coord false) _ _).symm
  have key : b.coord false (b false) = 1 := b.repr_self_apply false false
  erw [key,smul_eq_mul,mul_one]

include d in
theorem local_wedge (e : LineFrame M.obj U) (u : IsAffineOpen U) :
    ∃ b : Pair V U, Adapted i q (unitFrame U) b ∧ q.app U (b true) = e.section₀ ∧
      ∀ (a : 𝟙_ X.Modules ⟶ V) v, e.synthesis.symm ((wedgeInRow d a).app U v) =
        areaForm b v (a.app U (1 : Γ(X,U))) := by
  obtain ⟨s,l⟩ := (shortExact_map_sectionsFunctor d u).moduleCat_surjective_g e.section₀
  obtain ⟨b,k,r⟩ := adapted d u (unitFrame U) e s l
  have v : q.app U (b true) = e.section₀ := (congrArg (q.app U) r).trans l
  exact ⟨b,k,v,wedge_value d k v⟩
end

section
/-! The alternating quotient kills the new direction and restricts on the old one to the original projection -/
variable (d : (ShortComplex.mk _ _ z).ShortExact) (a : 𝟙_ X.Modules ⟶ V)

theorem unit_equality {f g : 𝟙_ X.Modules ⟶ M.obj}
    (h : ∀ (O : X.Opens) (_ : IsAffineOpen O) (_ : LineFrame M.obj O),
      f.app O (1 : Γ(X,O)) = g.app O (1 : Γ(X,O))) : f = g := by
  apply TauCeti.SheafOfModules.hom_ext_of_isBasis (line_basis M)
  intro c r
  let F := ((sectionsFunctor c.dom).map f).hom
  let G := ((sectionsFunctor c.dom).map g).hom
  have u : F (unitFrame c.dom).section₀ = G (unitFrame c.dom).section₀ :=
    h c.dom c.affine c.frame
  obtain ⟨y,s⟩ := (unitFrame c.dom).at_self.2 r
  change F r = G r
  change y • (unitFrame c.dom).section₀ = r at s
  erw [← s,_root_.map_smul,_root_.map_smul,u]

theorem wedge_self : a ≫ wedgeInRow d a = 0 := by
  apply unit_equality
  intro O u e
  obtain ⟨b,_,_,t⟩ := local_wedge d e u
  change (wedgeInRow d a).app O (a.app O (1 : Γ(X,O))) = 0
  apply e.synthesis.symm.injective
  rw [map_zero,t]
  exact area_zero b _

theorem wedge_include : i ≫ wedgeInRow d a = a ≫ q := by
  apply unit_equality
  intro O u e
  obtain ⟨b,k,w,t⟩ := local_wedge d e u
  change (wedgeInRow d a).app O (i.app O (1 : Γ(X,O))) = q.app O (a.app O (1 : Γ(X,O)))
  apply e.synthesis.symm.injective
  have l : i.app O (1 : Γ(X,O)) = b false := k.includes
  erw [t,l,adapted_last (z:=z) k w,area_value,b.repr_self_apply false false,b.repr_self_apply false true]
  simp

theorem wedge_keeps {Y : Scheme.{u}} (g : Y ⟶ X)
    (r : (Scheme.Modules.pullback g).map (a ≫ q) = 0) :
    (Scheme.Modules.pullback g).map (i ≫ wedgeInRow d a) = 0 := by
  rw [wedge_include]
  exact r
end

section
/-! The original line is the quotient for every subbundle section and the quotient keeps the prescribed jets -/
variable (d : (ShortComplex.mk _ _ z).ShortExact) (a : 𝟙_ X.Modules ⟶ V)

theorem wedge_primitive (h : IsAffineOpen U) (e : LineFrame M.obj U)
    (c : Pair V U) (r : a.app U (1 : Γ(X,U)) = c false) :
    Function.Surjective ((sectionsFunctor U).map (wedgeInRow d a)).hom ∧
    ∀ v, (wedgeInRow d a).app U v = 0 → ∃ y, a.app U y = v := by
  obtain ⟨b,_,_,t⟩ := local_wedge d e h
  have l := area_projection b c
  constructor
  · intro y
    obtain ⟨v,hv⟩ := l.1 (e.synthesis.symm y)
    refine ⟨v,e.synthesis.symm.injective ?_⟩
    exact (t a v).trans ((congrArg (areaForm b v) r).trans hv)
  · intro v hv
    have k : areaForm b v (c false) = 0 :=
      (congrArg (areaForm b v) r).symm.trans ((t a v).symm.trans
        ((congrArg e.synthesis.symm hv).trans (map_zero _)))
    obtain ⟨y,hy⟩ := l.2 v k
    refine ⟨y • (unitFrame U).section₀,?_⟩
    exact (_root_.map_smul ((sectionsFunctor U).map a).hom y (unitFrame U).section₀).trans
      ((congrArg (y • ·) r).trans hy)

theorem wedge_exact {L : InvertibleSheaf X} {p : V ⟶ L.obj} {h : a ≫ p = 0}
    (s : (ShortComplex.mk a p h).ShortExact) :
    (ShortComplex.mk a (wedgeInRow d a) (wedge_self d a)).ShortExact := by
  let S := ShortComplex.mk a (wedgeInRow d a) (wedge_self d a)
  have b := cover s M
  have f (c : Chart a p M.obj) :=
    wedge_primitive d a c.affine c.twist c.pair c.good.includes
  have hπ : Epi (wedgeInRow d a) :=
    Hom.epi_of_surjective_app_of_isBasis _ b (fun c => (f c).1)
  refine {mono_f := s.mono_f, epi_g := hπ, exact := ?_}
  apply S.exact_of_isBasis_sectionsFunctor b
  rintro _ ⟨c,rfl⟩
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  exact (f c).2
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
