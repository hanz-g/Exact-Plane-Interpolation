import EPIPaperICommonApplicationDirectionsOnTheCone

/-! Translated sublines with the prescribed projected direction and an arbitrary source line -/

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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable {D M : InvertibleSheaf X} {i : D.obj ⟶ V} {q : V ⟶ M.obj} {z : i ≫ q = 0}
variable (d : (ShortComplex.mk _ _ z).ShortExact) (a : D.obj ⟶ V)

section
/-! Tensoring with a line commutes with a constant linear combination of arrows -/
theorem scalar_right (D : InvertibleSheaf X) (V : X.Modules) (x : Γ(X,⊤)) :
    (tensorRight D.obj).map (V.globalSectionsSmul x) = (V ⊗ D.obj).globalSectionsSmul x := by
  apply check_on_line D
  intro O e v
  obtain ⟨s,rfl⟩ := (twistFrame V e).surjective v
  change ((V.globalSectionsSmul x) ▷ D.obj).app O
    (tmulRight V (L:=D.obj) e.section₀ s) = _
  rw [whiskerRight_app_tmulRight]
  exact _root_.map_smul (tmulRight V (L:=D.obj) e.section₀) (baseMap O.leTop x) s

def slide (i a : T ⟶ V) (t : K) : T ⟶ V :=
  a + i ≫ V.globalSectionsSmul (baseRingToGlobalSections K X t)

theorem slide_app (i a : T ⟶ V) (t : K) (w : Γ(T,U)) :
    (slide i a t).app U w = a.app U w + algebraMap K Γ(X,U) t • i.app U w := by
  rw [slide,Hom.add_app,Hom.comp_app,globalSectionsSmul_app]
  rfl

abbrev clearLine (D : InvertibleSheaf X) := D.tensorRightDualEquivalence.functor

abbrev clearUnit (D : InvertibleSheaf X) :
    𝟙_ X.Modules ≅ (clearLine D).obj D.obj := D.evaluationDualIso.symm

abbrev asVector (a : D.obj ⟶ V) : 𝟙_ X.Modules ⟶ (clearLine D).obj V :=
  (clearUnit D).hom ≫ (clearLine D).map a

theorem vector_slide (i a : D.obj ⟶ V) (t : K) :
    asVector (D:=D) (slide i a t) =
      translateBy (asVector (D:=D) i) (asVector (D:=D) a) t := by
  let _ : (clearLine D).Additive := (clearLine D).additive_of_preserves_binary_products
  unfold asVector slide translateBy
  rw [Functor.map_add,Functor.map_comp,Preadditive.comp_add,Category.assoc]
  rw [show (clearLine D).map (V.globalSectionsSmul (baseRingToGlobalSections K X t)) =
    ((clearLine D).obj V).globalSectionsSmul (baseRingToGlobalSections K X t) from scalar_right D.dual _ _]
end

section
/-! Transport the quotient and the exactness condition through the line equivalence -/
def extendsTo (i : T ⟶ V) (W : X.Modules) : Prop :=
  ∃ (π : V ⟶ W) (w : i ≫ π = 0), (ShortComplex.mk _ _ w).ShortExact

theorem change_inclusion {U₁ : X.Modules} (i : T ⟶ V) (p : V ⟶ W) (w : i ≫ p = 0)
    (e : U₁ ≅ T) (w' : (e.hom ≫ i) ≫ p = 0) :
    (ShortComplex.mk _ _ w).ShortExact ↔ (ShortComplex.mk _ _ w').ShortExact := by
  let h : ShortComplex.mk _ _ w' ≅ ShortComplex.mk _ _ w :=
    ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (Category.comp_id _).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact ⟨ShortComplex.shortExact_of_iso h.symm,ShortComplex.shortExact_of_iso h⟩

theorem vector_zero (w : a ≫ q = 0) :
    asVector (D:=D) a ≫ (clearLine D).map q = 0 := by
  rw [asVector,Category.assoc,← Functor.map_comp,w,Functor.map_zero,comp_zero]

include d in
theorem vector_exact :
    (ShortComplex.mk _ _ (vector_zero (D:=D) (M:=M) i z)).ShortExact := by
  have := d.mono_f
  have := d.epi_g
  exact (change_inclusion _ _ ((ShortComplex.mk _ _ z).map (clearLine D)).zero
    (clearUnit D) _).mp (d.map (clearLine D))

theorem descends (h : extendsTo (asVector (D:=D) a) ((clearLine D).obj W)) :
    extendsTo a W := by
  obtain ⟨p,w,s⟩ := h
  let F := clearLine D
  obtain ⟨g,rfl⟩ := F.map_surjective p
  have u : a ≫ g = 0 := by
    apply F.map_injective
    rw [Functor.map_comp,Functor.map_zero]
    apply (cancel_epi (clearUnit D).hom).mp
    rw [comp_zero,← Category.assoc]
    exact w
  let S := ShortComplex.mk _ _ u
  have t : (S.map F).ShortExact := by
    apply (change_inclusion _ _ (S.map F).zero (clearUnit D) (by
      rw [Category.assoc,(S.map F).zero,comp_zero])).mpr
    exact s
  exact ⟨g,u,ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful F).mp t.exact)
    (F.mono_of_mono_map t.mono_f) (F.epi_of_epi_map t.epi_g)⟩
end

section
/-! Translate a morphism from any line by a single subbundle of the same type -/
abbrev clearQuotient (D M : InvertibleSheaf X) : InvertibleSheaf X :=
  ⟨(clearLine D).obj M.obj,by
    unfold clearLine
    rw [D.tensorRightDualEquivalence_functor]
    exact TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorObj M.obj D.dual.obj⟩

theorem vector_nonzero (n : a ≫ q ≠ 0) :
    (asVector (D:=D) a ≫ (clearLine D).map q).app ⊤ (1 : Γ(X,⊤)) ≠ 0 := by
  intro k
  have t : asVector (D:=D) a ≫ (clearLine D).map q = 0 := by
    apply unit_equality (M:=clearQuotient D M)
    intro O _ _
    exact unit_at_open (U:=O) k
  apply n
  apply (clearLine D).map_injective
  rw [Functor.map_zero,Functor.map_comp]
  apply (cancel_epi (clearUnit D).hom).mp
  rw [comp_zero,← Category.assoc]
  exact t

include d in
theorem cofinite_subline [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] (n : a ≫ q ≠ 0) :
    ∀ᶠ t : K in cofinite, extendsTo (slide i a t) M.obj := by
  have k := cofinite_translate (M:=clearQuotient D M) (K:=K)
    (vector_exact (M:=M) (D:=D) d) (asVector (D:=D) a)
    (vector_nonzero (D:=D) (M:=M) a n)
  filter_upwards [k] with t ht
  apply descends (D:=D)
  rw [vector_slide]
  exact ⟨_,_,ht⟩
end

section
/-! A cofinite set of members of any pencil spans a cofinite set of normalized directions -/
theorem avoid_direction {a b : K} (n : a = 0 → b ≠ 0) :
    ∀ᶠ y : K in cofinite, a + y*b ≠ 0 := by
  apply Set.Subsingleton.finite
  intro y hy t ht
  have h := not_not.mp (show ¬ (a + y*b ≠ 0) from hy)
  have k := not_not.mp (show ¬ (a + t*b ≠ 0) from ht)
  have hb : b ≠ 0 := fun z => n (by simpa [z] using h) z
  exact mul_right_cancel₀ hb (add_left_cancel (h.trans k.symm))

theorem slope_choice {a b c d : K} (n : a*d - b*c ≠ 0) {F : K → Prop}
    (s : ∀ᶠ t in cofinite, F t) :
    ∀ᶠ y in cofinite, ∃ t k : K, F t ∧ k ≠ 0 ∧
      k * (a + t*c) = -y ∧ k * (b + t*d) = 1 := by
  have h : ∀ t : K, a + t*c = 0 → b + t*d ≠ 0 := by
    intro t x z
    apply n
    linear_combination d * x - c * z
  have w : ∀ᶠ y in cofinite, ∀ t ∈ {t | ¬ F t}, (a + t*c) + y*(b + t*d) ≠ 0 :=
    (eventually_all_finite (eventually_cofinite.mp s)).mpr fun t _ => avoid_direction (h t)
  have r : c = 0 → d ≠ 0 := by
    intro e f
    simp [e,f] at n
  filter_upwards [w,avoid_direction r] with y v u
  let t := -(a + y*b) / (c + y*d)
  have l : t * (c + y*d) = -(a + y*b) := div_mul_cancel₀ _ u
  have z : a + t*c + y*(b + t*d) = 0 := by linear_combination l
  have p : b + t*d ≠ 0 := by
    intro m
    apply h t _ m
    simpa [m] using z
  refine ⟨t,(b+t*d)⁻¹,Classical.byContradiction (fun j => v t j z),inv_ne_zero p,?_,inv_mul_cancel₀ p⟩
  have k : a + t*c = -y * (b+t*d) := by linear_combination z
  rw [k,mul_left_comm,inv_mul_cancel₀ p,mul_one]
end

section
/-! Exactness and the fixed direction survive a scalar change of source -/
def normalizedSlide (i a : T ⟶ V) (t k : K) : T ⟶ V :=
  T.globalSectionsSmul (baseRingToGlobalSections K X k) ≫ slide i a t

theorem normalized_value (i a : T ⟶ V) (t k : K) (w : Γ(T,U)) :
    (normalizedSlide i a t k).app U w = algebraMap K Γ(X,U) k •
      (a.app U w + algebraMap K Γ(X,U) t • i.app U w) := by
  rw [normalizedSlide,globalSectionsSmul_naturality,Hom.comp_app,globalSectionsSmul_app,
    ← slide_app]
  rfl

theorem normalized_exact (i a : T ⟶ V) (t k : K) (n : k ≠ 0)
    (s : extendsTo (slide i a t) W) : extendsTo (normalizedSlide i a t k) W := by
  obtain ⟨π,w,r⟩ := s
  obtain ⟨u,y⟩ := (isUnit_iff_ne_zero.mpr n).map (baseRingToGlobalSections K X)
  unfold normalizedSlide
  rw [← y]
  let e := asIso (T.globalSectionsSmul u)
  exact ⟨π,by rw [Category.assoc,w,comp_zero],(change_inclusion _ _ w e _).mp r⟩

theorem normalized_direction {Y : Scheme.{u}} (f : Y ⟶ X) (i a : T ⟶ V)
    (q : V ⟶ W) (t k : K)
    (m : (Scheme.Modules.pullback f).map (i ≫ q) = 0)
    (n : (Scheme.Modules.pullback f).map (a ≫ q) = 0) :
    (Scheme.Modules.pullback f).map (normalizedSlide i a t k ≫ q) = 0 := by
  rw [normalizedSlide,Category.assoc,slide,Preadditive.add_comp,Category.assoc,
    globalSectionsSmul_naturality q,← Category.assoc i q,Functor.map_comp,Functor.map_add,n,
    Functor.map_comp,m,zero_comp,add_zero,comp_zero]
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
