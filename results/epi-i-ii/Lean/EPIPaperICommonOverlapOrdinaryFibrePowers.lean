import EPIPaperICommonOverlapLiftingOrdinaryFrames

/-! I, §7.5. Hom, duals, products and arbitrary corrected powers of the ordinary generators on the closed fibre, independent of all lifts. -/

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
/-! I, §7.5. Independence of the induced Hom generator on the closed locus from both choices of lift. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} (a : LineFrame ((pullback p).obj M) T)
  (b : LineFrame ((pullback p).obj N) T)
variable {A B : Y.Opens}
variable {a b}

def TwoLifts.target (v : TwoLifts a b A) : LineFrame ((pullback p).obj (homSheaf M N)) A :=
  (homFrame v.left v.right).over p v.above

theorem TwoLifts.consistent (i : B ⟶ A) (v : TwoLifts a b A) (w : TwoLifts a b B) :
    (v.target.restrict i).section₀ = w.target.section₀ := by
  let D := v.domain ⊓ w.domain
  let j := (inf_le_left : D ≤ v.domain)
  let k := (inf_le_right : D ≤ w.domain)
  have e : B ≤ p ⁻¹ᵁ D := le_inf (i.le.trans v.above) w.above
  let φ := (p.appLE D B e).hom
  obtain ⟨x,h⟩ := (v.left.restrict (homOfLE j)).ratio (w.left.restrict (homOfLE k))
  obtain ⟨y,r⟩ := (v.right.restrict (homOfLE j)).ratio (w.right.restrict (homOfLE k))
  obtain ⟨z,s⟩ := ((homFrame v.left v.right).restrict (homOfLE j)).ratio
    ((homFrame w.left w.right).restrict (homOfLE k))
  have x₀ : φ x = 1 := ratio_one a i v.first w.first j k e h
  have y₀ : φ y = 1 := ratio_one b i v.second w.second j k e r
  refine (frame_over_scale _ _ v.above w.above i j k e s).trans ?_
  rw [homFrame_restrict,homFrame_restrict] at s
  have d := congrArg φ (hom_cross h r s)
  rw [map_mul,x₀,y₀,mul_one] at d
  exact (congrArg (· • w.target.section₀) d).trans (one_smul _ _)
end

section
/-! I, §7.5. A global ordinary Hom generator on the closed open with the formula for any pair of simultaneous lifts. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}

structure OnFibre (M : X.Modules) (T : Y.Opens) where
  ord : Ordinary p M T
  gen₀ : LineFrame ((pullback p).obj M) T

variable {p} [IsClosedImmersion p] (a : OnFibre p M T) (b : OnFibre p N T)

theorem compatible_hom :
    ∃ f : LineFrame ((pullback p).obj (homSheaf M N)) T,
      ∀ (V : Y.Opens) (h : V ≤ T) (v : TwoLifts a.gen₀ b.gen₀ V),
        gen f h = v.target.section₀ :=
  glue_frames (basis_lifts _ _ a.ord b.ord) (fun _ => TwoLifts.target)
    (fun _ => TwoLifts.consistent)

def OnFibre.hom : OnFibre p (homSheaf M N) T :=
  ⟨a.ord.hom p b.ord,(compatible_hom a b).choose⟩

theorem OnFibre.hom_eq (i : J ≤ T) (l : J ≤ p ⁻¹ᵁ U)
    {m : LineFrame M U} {n : LineFrame N U}
    (k : (m.over p l).section₀ = gen a.gen₀ i)
    (d : (n.over p l).section₀ = gen b.gen₀ i) :
    ((homFrame m n).over p l).section₀ = gen (a.hom b).gen₀ i :=
  ((compatible_hom a b).choose_spec J i ⟨U,m,n,l,i,k,d⟩).symm
end

section
/-! I, §7.5. Unit, dual and product, including restrictions of every representative on the total family. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
open CategoryTheory.MonoidalCategory

def fibreUnit (T : Y.Opens) : OnFibre p (𝟙_ X.Modules) T :=
  ⟨fun _ _ => ⟨⊤,True.intro,⟨unitFrame _⟩⟩,(unitFrame ⊤).over p le_top⟩

theorem fibreUnit_eq (i : J ≤ T) (l : J ≤ p ⁻¹ᵁ U) :
    ((unitFrame U).over p l).section₀ = gen (fibreUnit p T).gen₀ i := by
  let m : LineFrame (𝟙_ X.Modules) ⊤ := unitFrame _
  have g : (unitFrame U).section₀ = shrink (𝟙_ X.Modules) U.leTop m.section₀ :=
    (map_one (X.presheaf.map U.leTop.op).hom).symm
  refine Eq.trans ?_ (frame_over_restrict m (T:=T) (p:=p) le_top (homOfLE i)).symm
  exact (congrArg (p.pullbackSectionsLE (𝟙_ X.Modules) U J l) g).trans
    (p.pullbackSectionsLE_map _ _ J _ U.leTop l _)

variable {p} [IsClosedImmersion p] (a : OnFibre p M T) (b : OnFibre p N T)

def OnFibre.dual : OnFibre p (dualOf M) T := a.hom (fibreUnit p T)
def OnFibre.prod : OnFibre p (product M N) T := a.dual.hom b

theorem OnFibre.dual_eq (i : J ≤ T) (l : J ≤ p ⁻¹ᵁ U)
    {m : LineFrame M U} (k : (m.over p l).section₀ = gen a.gen₀ i) :
    ((dualFrame m).over p l).section₀ = gen a.dual.gen₀ i :=
  a.hom_eq _ i l k (fibreUnit_eq p i l)

theorem OnFibre.prod_eq (i : J ≤ T) (l : J ≤ p ⁻¹ᵁ U)
    {m : LineFrame M U} {n : LineFrame N U}
    (k : (m.over p l).section₀ = gen a.gen₀ i) (e : (n.over p l).section₀ = gen b.gen₀ i) :
    ((prodFrame m n).over p l).section₀ = gen (a.prod b).gen₀ i :=
  a.dual.hom_eq b i l (a.dual_eq i l k) e
end

section
/-! I, §7.5. Ordered generators for the corrected columns on the ordinary part of the closed fibre. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} [IsClosedImmersion p] (a : OnFibre p M T)
    (b : OnFibre p N T) (c : OnFibre p P T)

def OnFibre.rep : ∀ d, OnFibre p (repeated M N d) T
  | 0 => b
  | d+1 => a.prod (OnFibre.rep d)

def OnFibre.col (d : ℕ) (j : Fin (d+1)) : OnFibre p (columns M N P d j) T :=
  a.rep (b.rep c j.val) (d-j.val)

theorem OnFibre.rep_eq (i : J ≤ T) (l : J ≤ p ⁻¹ᵁ U)
    {m : LineFrame M U} {n : LineFrame N U}
    (k : (m.over p l).section₀ = gen a.gen₀ i) (e : (n.over p l).section₀ = gen b.gen₀ i)
    (d : ℕ) :
    ((repeatedFrame m n d).over p l).section₀ = gen (a.rep b d).gen₀ i := by
  induction d with
  | zero => exact e
  | succ d h => exact a.prod_eq (a.rep b d) i l k h

theorem OnFibre.col_eq (i : J ≤ T) (l : J ≤ p ⁻¹ᵁ U)
    {m : LineFrame M U} {n : LineFrame N U} {r : LineFrame P U}
    (k : (m.over p l).section₀ = gen a.gen₀ i) (e : (n.over p l).section₀ = gen b.gen₀ i)
    (v : (r.over p l).section₀ = gen c.gen₀ i) (d : ℕ) (j : Fin (d+1)) :
    ((columnFrame m n r d j).over p l).section₀ = gen (a.col b c d j).gen₀ i :=
  a.rep_eq (b.rep c j.val) i l k (b.rep_eq c i l e v j.val) (d-j.val)
end

end
end EPI.FastChain.Overlap
