import EPIPaperICommonOverlapGlueFramedBasis
import EPIPaperICommonOverlapAdaptedPairs
import EPIPaperICommonLineCoverRelativeTwist

/-! I, §7.5. The coherent column model restricts to the actual twisted symmetric power on the open fibre, with the specified adapted basis. -/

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
/-! I, §7.5. Affine opens equipped with three ambient trivializations cover the open fibre. -/
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {Y : Scheme.{u}} {p : Y ⟶ X} {J T : Y.Opens}

/-- The affine open upstairs may be smaller than the inverse image.
The three generators live downstairs, on an arbitrary common open. -/
structure Triple (p : Y ⟶ X) (M N P : X.Modules) (J : Y.Opens) where
  aff : IsAffineOpen J
  domain : X.Opens
  inside : J ≤ p ⁻¹ᵁ domain
  sub : LineFrame M domain
  quot : LineFrame N domain
  twist : LineFrame P domain

theorem pulled_frame [IsOpenImmersion p] (b : isInvertible Y ((pullback p).obj M)) (x : Y) :
    ∃ J : Y.Opens, x ∈ J ∧ Nonempty (LineFrame (M.restrict p) J) := by
  let L : InvertibleSheaf Y := ⟨(pullback p).obj M,b⟩
  obtain ⟨J,h,⟨e⟩⟩ := line_around L x
  exact ⟨J,h,⟨e.via ((restrictFunctorIsoPullback p).app M).symm⟩⟩

theorem triple_cover [IsOpenImmersion p]
    (a : isInvertible Y ((pullback p).obj M)) (b : isInvertible Y ((pullback p).obj N))
    (d : isInvertible Y ((pullback p).obj P)) (T : Y.Opens) :
    BasisBelow T (Triple p M N P) := by
  intro W _ x k
  obtain ⟨A,r,⟨m⟩⟩ := pulled_frame a x
  obtain ⟨B,s,⟨n⟩⟩ := pulled_frame b x
  obtain ⟨C,t,⟨l⟩⟩ := pulled_frame d x
  obtain ⟨J,v,h,u⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ (A ⊓ (B ⊓ C)) from ⟨k,r,s,t⟩)
  have i := u.trans inf_le_right
  have j := i.trans inf_le_right
  exact ⟨J,u.trans inf_le_left,h,⟨⟨v,p ''ᵁ J,(p.preimage_image_eq J).ge,
    imageFrame p (m.restrict (homOfLE (i.trans inf_le_left))),
    imageFrame p (n.restrict (homOfLE (j.trans inf_le_left))),
    imageFrame p (l.restrict (homOfLE (j.trans inf_le_right)))⟩⟩⟩
end

section
/-! I, §7.5. Compare two ambient generators on the image of a smaller open in the fibre. -/
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {Y : Scheme.{u}} {p : Y ⟶ X} {J T : Y.Opens}

theorem frame_over_restrict (m : LineFrame M U) (h : T ≤ p ⁻¹ᵁ U) (i : J ⟶ T) :
    ((m.over p h).restrict i).section₀ =
      p.pullbackSectionsLE M U J (i.le.trans h) m.section₀ :=
  p.presheaf_map_pullbackSectionsLE M U T h i m.section₀

theorem frame_over_scale (m : LineFrame M U) (n : LineFrame M O)
    (h : T ≤ p ⁻¹ᵁ U) (k : J ≤ p ⁻¹ᵁ O) (i : J ⟶ T)
    (l : V ≤ U) (r : V ≤ O) (v : J ≤ p ⁻¹ᵁ V) {x : Γ(X,V)}
    (e : (m.restrict (homOfLE l)).section₀ = x • (n.restrict (homOfLE r)).section₀) :
    ((m.over p h).restrict i).section₀ =
      p.appLE V J v x • (n.over p k).section₀ := by
  refine (frame_over_restrict m h i).trans ?_
  let f := p.pullbackSectionsLE M V J v
  exact (p.pullbackSectionsLE_map M U J (i.le.trans h) (homOfLE l) v _).symm.trans
    ((congrArg f e).trans ((f.map_smulₛₗ _ _).trans
      (congrArg (p.appLE V J v x • ·)
        (p.pullbackSectionsLE_map M O J k (homOfLE r) v n.section₀))))
end

section
/-! I, §7.5. All column rescalings are products of the same three ratios. -/
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {Y : Scheme.{u}} {p : Y ⟶ X} {J T : Y.Opens}
variable (a : Triple p M N P T) (b : Triple p M N P J)

abbrev Triple.left := a.sub.over p a.inside
abbrev Triple.right := a.quot.over p a.inside
abbrev Triple.last := a.twist.over p a.inside

def Triple.cols (d : ℕ) (j : Fin (d+1)) :
    LineFrame (pulled p (columns M N P d) j) T :=
  (columnFrame a.sub a.quot a.twist d j).over p a.inside

theorem Triple.ratios (i : J ⟶ T) (d : ℕ) :
    ∃ x y z : Γ(Y,J),
      (a.left.restrict i).section₀ = x • b.left.section₀ ∧
      (a.right.restrict i).section₀ = y • b.right.section₀ ∧
      (a.last.restrict i).section₀ = z • b.last.section₀ ∧
      ∀ j : Fin (d+1), ((a.cols d j).restrict i).section₀ =
        (x^(d-j.val) * (y^j.val*z)) • (b.cols d j).section₀ := by
  let W := a.domain ⊓ b.domain
  let l := (inf_le_left : W ≤ a.domain)
  let r := (inf_le_right : W ≤ b.domain)
  have v : J ≤ p ⁻¹ᵁ W := le_inf (i.le.trans a.inside) b.inside
  let φ := (p.appLE W J v).hom
  obtain ⟨x,h⟩ := (a.sub.restrict (homOfLE l)).ratio (b.sub.restrict (homOfLE r))
  obtain ⟨y,k⟩ := (a.quot.restrict (homOfLE l)).ratio (b.quot.restrict (homOfLE r))
  obtain ⟨z,s⟩ := (a.twist.restrict (homOfLE l)).ratio (b.twist.restrict (homOfLE r))
  refine ⟨φ x,φ y,φ z,
    frame_over_scale _ _ a.inside b.inside i l r v h,
    frame_over_scale _ _ a.inside b.inside i l r v k,
    frame_over_scale _ _ a.inside b.inside i l r v s,?_⟩
  intro j
  rw [← map_pow,← map_pow,← map_mul,← map_mul]
  apply frame_over_scale _ _ a.inside b.inside i l r v
  rw [column_restrict,column_restrict]
  exact column_scale _ _ _ d h k s j
end

section
/-! I, §7.5. Compare reconstructed columns with a twisted binary form on every trivialization. -/
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {Y : Scheme.{u}} {p : Y ⟶ X} {J T : Y.Opens}
open CategoryTheory.Limits MonoidalCategory EPI.NativeSymmetricLineSheaf
variable {G : Y.Modules} {D : EPI.ExtRow ((Scheme.Modules.pullback p).obj M)
    ((Scheme.Modules.pullback p).obj N)} {L : Y.Opens}
    {e : IsoOn D.E (((Scheme.Modules.pullback p).obj M) ⊞ ((Scheme.Modules.pullback p).obj N)) L}
    [((Scheme.Modules.pullback p).obj M).IsQuasicoherent]
    [((Scheme.Modules.pullback p).obj N).IsQuasicoherent] [D.E.IsQuasicoherent]
    {d : ℕ} (s : SplitAt D.i D.p e) (q : IsoOn G (∏ᶜ pulled p (columns M N P d)) L)

def interpret (h : T ≤ L) (a : Triple p M N P T) :
    (sectionsFunctor T).obj G ≃ₗ[Γ(Y,T)]
      (sectionsFunctor T).obj (symPow D.E d ⊗ (Scheme.Modules.pullback p).obj P) :=
  (inColumns q h (a.cols d)).symm.trans
    (localForm a.aff (splitPair s h a.aff a.left a.right) a.last d)

theorem interpret_col (h : T ≤ L) (a : Triple p M N P T) (v : Fin (d+1) → Γ(Y,T)) :
    interpret s q h a (inColumns q h (a.cols d) v) =
      localForm a.aff (splitPair s h a.aff a.left a.right) a.last d v :=
  congrArg (localForm a.aff (splitPair s h a.aff a.left a.right) a.last d)
    ((inColumns q h (a.cols d)).symm_apply_apply _)

theorem interpret_res (h : T ≤ L) (a : Triple p M N P T) (i : J ⟶ T)
    (b : Triple p M N P J) (z : Γ(G,T)) :
    interpret s q (i.le.trans h) b (shrink G i z) =
      shrink (symPow D.E d ⊗ (Scheme.Modules.pullback p).obj P) i (interpret s q h a z) := by
  obtain ⟨v,rfl⟩ := (inColumns q h (a.cols d)).surjective z
  obtain ⟨x,y,r,l,k,u,c⟩ := a.ratios b i d
  let w := fun j : Fin (d+1) => x^(d-j.val) * (y^j.val*r)
  have f := (inColumns_res q h (a.cols d) i v).trans
    (inColumns_scale q (i.le.trans h) (b.cols d) _ w c (res i.le ∘ v))
  refine (congrArg (interpret s q (i.le.trans h) b) f).trans ((interpret_col s q (i.le.trans h) b _).trans ?_)
  refine Eq.trans ?_ (congrArg (shrink (symPow D.E d ⊗ (Scheme.Modules.pullback p).obj P) i)
    (interpret_col s q h a v)).symm
  exact (res_form i a.aff b.aff _ _ _ b.last x y r
    (pair_left s h a.left a.right a.aff i b.aff b.right x l)
    (pair_right s h a.left a.right a.aff i b.aff b.left y k) u v).symm
end

section
/-! I, §7.5. The split presentation identifies the whole restriction, independently of ambient frames. -/
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {Y : Scheme.{u}} {p : Y ⟶ X} {J T : Y.Opens}
open CategoryTheory.Limits MonoidalCategory EPI.NativeSymmetricLineSheaf
variable {G : Y.Modules} {D : EPI.ExtRow ((Scheme.Modules.pullback p).obj M)
    ((Scheme.Modules.pullback p).obj N)} {L : Y.Opens}
    {e : IsoOn D.E (((Scheme.Modules.pullback p).obj M) ⊞ ((Scheme.Modules.pullback p).obj N)) L}
    [((Scheme.Modules.pullback p).obj M).IsQuasicoherent]
    [((Scheme.Modules.pullback p).obj N).IsQuasicoherent] [D.E.IsQuasicoherent]
    {d : ℕ} (s : SplitAt D.i D.p e) (q : IsoOn G (∏ᶜ pulled p (columns M N P d)) L)
variable (a : isInvertible Y ((Scheme.Modules.pullback p).obj M))
    (b : isInvertible Y ((Scheme.Modules.pullback p).obj N))
    (t : isInvertible Y ((Scheme.Modules.pullback p).obj P)) [IsOpenImmersion p]

def interpretBasis :
    IsoBasis G (symPow D.E d ⊗ (Scheme.Modules.pullback p).obj P) L (Triple p M N P) where
  cover := triple_cover a b t L
  app h w := interpret s q h w
  natural h w i u z := interpret_res s q h w i u z

def interpretIso :
    IsoOn G (symPow D.E d ⊗ (Scheme.Modules.pullback p).obj P) L :=
  (interpretBasis s q a b t).iso

theorem interpretIso_apply (h : T ≤ L) (w : Triple p M N P T) (v : Fin (d+1) → Γ(Y,T)) :
    (interpretIso s q a b t).app h (inColumns q h (w.cols d) v) =
      localForm w.aff (splitPair s h w.aff w.left w.right) w.last d v :=
  ((interpretBasis s q a b t).iso_apply h w _).trans (interpret_col s q h w v)
end

section
/-! I, §7.5. The two local comparisons coincide. The signs and diagonal factors match on the overlap. -/
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {Y : Scheme.{u}} {p : Y ⟶ X} {J T : Y.Opens}
open CategoryTheory.Limits MonoidalCategory EPI.NativeSymmetricLineSheaf
variable {G : Y.Modules} {D : EPI.ExtRow ((Scheme.Modules.pullback p).obj M)
    ((Scheme.Modules.pullback p).obj N)} {L : Y.Opens}
    {e : IsoOn D.E (((Scheme.Modules.pullback p).obj M) ⊞ ((Scheme.Modules.pullback p).obj N)) L}
    [((Scheme.Modules.pullback p).obj M).IsQuasicoherent]
    [((Scheme.Modules.pullback p).obj N).IsQuasicoherent] [D.E.IsQuasicoherent]
    {d : ℕ} {m : LineFrame M U} {n : LineFrame N U} {r : LineFrame P U}
variable (a : isInvertible Y ((Scheme.Modules.pullback p).obj M))
    (b : isInvertible Y ((Scheme.Modules.pullback p).obj N))
    (t : isInvertible Y ((Scheme.Modules.pullback p).obj P)) [IsOpenImmersion p]
variable {c : Γ(X,U ⊓ O)}
    (R : Realization (U:=p ⁻¹ᵁ U) (O:=p ⁻¹ᵁ O) D
      (entry (O:=p ⁻¹ᵁ O) (m.onPreimage p) (n.onPreimage p) (p.app (U ⊓ O) c)))
    (A : PowerCharts (O:=p ⁻¹ᵁ O) G (pulledFrames p (columnFrame m n r d)) (p.app (U ⊓ O) c))

theorem agree_interpret (w : IsAffineOpen T) (h : T ≤ p ⁻¹ᵁ U) (v : T ≤ p ⁻¹ᵁ O)
    (z : Γ(G,T)) :
    (interpretIso R.inside A.near a b t).app h z =
      (interpretIso R.outside A.far a b t).app v z := by
  let f : Triple p M N P T := ⟨w,U,h,m,n,r⟩
  let y := res (U:=(p ⁻¹ᵁ U) ⊓ (p ⁻¹ᵁ O)) (le_inf h v) (p.app (U ⊓ O) c)
  let k := splitPair R.inside h w f.left f.right
  let l := splitPair R.outside v w f.left f.right
  have x₀ : l false = k false :=
    (first_term R.outside v f.left f.right w).symm.trans (first_term R.inside h f.left f.right w)
  have x₁ : l true = k true + y • k false := R.second_change w h v
  obtain ⟨u,rfl⟩ := (inColumns A.far v (f.cols d)).surjective z
  refine (congrArg ((interpretIso R.inside A.near a b t).app h)
    (A.overlap h v u)).trans ?_
  exact (interpretIso_apply R.inside A.near a b t h f (AffineParameters.shear y d u)).trans
    ((form_shear w l k f.last y x₀ x₁ u).symm.trans
      (interpretIso_apply R.outside A.far a b t v f u).symm)
end

section
/-! I, §7.5. Global comparison with the twisted symmetric power and the marked binary basis. -/
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {Y : Scheme.{u}} {p : Y ⟶ X} {J T : Y.Opens}
open CategoryTheory.Limits MonoidalCategory EPI.NativeSymmetricLineSheaf
variable {G : Y.Modules} {D : EPI.ExtRow ((Scheme.Modules.pullback p).obj M)
    ((Scheme.Modules.pullback p).obj N)} {L : Y.Opens}
    {e : IsoOn D.E (((Scheme.Modules.pullback p).obj M) ⊞ ((Scheme.Modules.pullback p).obj N)) L}
    [((Scheme.Modules.pullback p).obj M).IsQuasicoherent]
    [((Scheme.Modules.pullback p).obj N).IsQuasicoherent] [D.E.IsQuasicoherent]
    {d : ℕ} {m : LineFrame M U} {n : LineFrame N U} {r : LineFrame P U}
variable (a : isInvertible Y ((Scheme.Modules.pullback p).obj M))
    (b : isInvertible Y ((Scheme.Modules.pullback p).obj N))
    (t : isInvertible Y ((Scheme.Modules.pullback p).obj P)) [IsOpenImmersion p]
variable {c : Γ(X,U ⊓ O)}
    (R : Realization (U:=p ⁻¹ᵁ U) (O:=p ⁻¹ᵁ O) D
      (entry (O:=p ⁻¹ᵁ O) (m.onPreimage p) (n.onPreimage p) (p.app (U ⊓ O) c)))
    (A : PowerCharts (O:=p ⁻¹ᵁ O) G (pulledFrames p (columnFrame m n r d)) (p.app (U ⊓ O) c))
open EPI.FastChain.LineCover

include a b t R in
/-- The actual generic comparison, including the specific marked
basis needed by the weighted tests. The generic curve is open and
the three corrected factors are lines there. -/
theorem compare_powers (cover : U ⊔ O = ⊤) (w : IsAffineOpen (p ⁻¹ᵁ U)) :
    ∃ (l : LineFrame ((Scheme.Modules.pullback p).obj M) (p ⁻¹ᵁ U))
      (B : Pair D.E (p ⁻¹ᵁ U)) (L : LineFrame ((Scheme.Modules.pullback p).obj P) (p ⁻¹ᵁ U))
      (η : G ≅ symPow D.E d ⊗ (Scheme.Modules.pullback p).obj P),
        Adapted D.i D.p l B ∧ A.frame = binaryFrame w B L η := by
  obtain ⟨η,g,_⟩ := IsoOn.glue_affine (pull_cover p cover)
    (interpretIso R.inside A.near a b t) (interpretIso R.outside A.far a b t)
    (fun _ => agree_interpret a b t R A)
  let f : Triple p M N P (p ⁻¹ᵁ U) := ⟨w,U,le_rfl,m,n,r⟩
  let B := splitPair R.inside le_rfl w f.left f.right
  refine ⟨f.left,B,f.last,η,split_adapted R.inside le_rfl f.left f.right w,?_⟩
  apply binaryFrame_test
  intro j
  let v := Pi.basisFun Γ(Y,p ⁻¹ᵁ U) (Fin (d+1)) j
  have e : f.cols d = pulledFrames p (columnFrame m n r d) :=
    funext fun i => line_eq (gen_self ((columnFrame m n r d i).onPreimage p))
  have k := interpretIso_apply R.inside A.near a b t le_rfl f v
  rw [e] at k
  exact (g (p ⁻¹ᵁ U) le_rfl (A.frame j)).trans
    ((congrArg ((interpretIso R.inside A.near a b t).app le_rfl)
      (Module.Basis.map_apply (Pi.basisFun Γ(Y,p ⁻¹ᵁ U) (Fin (d+1)))
        (inColumns A.near le_rfl (pulledFrames p (columnFrame m n r d))) j)).trans k)
end

end
end EPI.FastChain.Overlap
