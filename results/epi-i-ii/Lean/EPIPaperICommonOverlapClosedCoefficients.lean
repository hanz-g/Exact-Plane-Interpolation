import EPIPaperICommonOverlapOrdinaryFibrePowers
import EPIPaperICommonCoordinateBasisOnOverlap

/-! I, §7.5. Evaluate ordinary coefficients of actual pullbacks by multiplication. Nonzero denominators come from any principal punctured overlap. -/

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
/-! I, §7.5. The coefficient of a total section in a chosen ordinary generator on the closed open. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} (a : OnFibre p M T) (h : J ≤ T) (k : J ≤ p ⁻¹ᵁ U)

def OnFibre.coord (h : J ≤ T) : (sectionsFunctor J).obj ((pullback p).obj M) ≃ₗ[Γ(Y,J)] Γ(Y,J) :=
  (a.gen₀.restrict (homOfLE h)).synthesis.symm

theorem OnFibre.coord_apply (z : Γ((pullback p).obj M,J)) :
    a.coord h z • gen a.gen₀ h = z :=
  (a.gen₀.restrict (homOfLE h)).synthesis.apply_symm_apply _

theorem OnFibre.coord_gen (r : Γ(Y,J)) : a.coord h (r • gen a.gen₀ h) = r :=
  (a.gen₀.restrict (homOfLE h)).synthesis.symm_apply_apply _

def OnFibre.value (h : J ≤ T) (k : J ≤ p ⁻¹ᵁ U) (z : Γ(M,U)) : Γ(Y,J) :=
  a.coord h (p.pullbackSectionsLE M U J k z)

theorem OnFibre.value_res {B : Y.Opens} (j : B ⟶ J) (z : Γ(M,U)) :
    res j.le (a.value h k z) = a.value (j.le.trans h) (j.le.trans k) z := by
  apply (a.gen₀.frame B (homOfLE (j.le.trans h))).injective
  refine (gen_scale a.gen₀ h j (a.value h k z)).symm.trans ?_
  refine (congrArg (shrink ((pullback p).obj M) j)
    (a.coord_apply h (p.pullbackSectionsLE M U J k z))).trans ?_
  exact (p.presheaf_map_pullbackSectionsLE M U J k j z).trans (a.coord_apply _ _).symm

theorem OnFibre.value_shrink {V : X.Opens} (i : V ⟶ U) (v : J ≤ p ⁻¹ᵁ V) (z : Γ(M,U)) :
    a.value h v (shrink M i z) = a.value h k z :=
  congrArg (a.coord h) (p.pullbackSectionsLE_map M U J k i v z)
end

section
/-! I, §7.5. Compute the ordinary coefficient by restricting to any open with a chosen lift. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} (a : OnFibre p M T) (h : J ≤ T) (k : J ≤ p ⁻¹ᵁ U)

theorem OnFibre.value_scaled {m : LineFrame M V}
    (l : V ⟶ U) (v : J ≤ p ⁻¹ᵁ V)
    (e : (m.over p v).section₀ = gen a.gen₀ h)
    {x : Γ(M,U)} {r : Γ(X,V)} (s : shrink M l x = r • m.section₀) :
    a.value h k x = p.appLE V J v r := by
  rw [← a.value_shrink h k l v x]
  exact (congrArg (a.coord h) ((congrArg (p.pullbackSectionsLE M V J v) s).trans
    (((p.pullbackSectionsLE M V J v).map_smulₛₗ r m.section₀).trans
      (congrArg (p.appLE V J v r • ·) e)))).trans (a.coord_gen _ _)

theorem value_of_unit (r : Γ(X,U)) :
    (fibreUnit p T).value h k r = p.appLE U J k r := by
  apply (fibreUnit p T).value_scaled h k (m:=unitFrame U) (𝟙 U) k (fibreUnit_eq p h k)
  change X.presheaf.map (𝟙 (op U)) r = r * 1
  rw [X.presheaf.map_id,mul_one]
  rfl

theorem over_narrow (m : LineFrame M U) (l : V ≤ U) (v : J ≤ p ⁻¹ᵁ V) :
    ((m.restrict (homOfLE l)).over p v).section₀ = (m.over p k).section₀ :=
  p.pullbackSectionsLE_map M U J k (homOfLE l) v m.section₀
end

section
/-! I, §7.5. Evaluation of the Hom coefficient on any simultaneous lifted chart. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} (a : OnFibre p M T) (h : J ≤ T) (k : J ≤ p ⁻¹ᵁ U)
variable [IsClosedImmersion p] (b : OnFibre p N T)

theorem shrink_evaluation (m : LineFrame M V) (n : LineFrame N V)
    (j : V ⟶ U) {x : Γ(M,U)} {t : Γ(homSheaf M N,U)} {r u : Γ(X,V)}
    (z : shrink M j x = r • m.section₀)
    (w : shrink (homSheaf M N) j t = u • (homFrame m n).section₀) :
    shrink N j (localApply M N t (𝟙 U) x) = (u*r) • n.section₀ := by
  refine ((sectionHom t).natural le_rfl j x).symm.trans ?_
  refine (hom_shrink t j le_rfl _).symm.trans ?_
  rw [z,w,hom_smul_self]
  refine Eq.trans ?_ (mul_smul u r n.section₀).symm
  exact congrArg (u • ·) ((((sectionHom (homFrame m n).section₀).app le_rfl).map_smul
    r m.section₀).trans (congrArg (r • ·) (homFrame_eval _ _)))

theorem OnFibre.local_eval (x : Γ(M,U)) (t : Γ(homSheaf M N,U))
    (e : TwoLifts a.gen₀ b.gen₀ J) :
    b.value h k (localApply M N t (𝟙 U) x) = (a.hom b).value h k t * a.value h k x := by
  let V := e.domain ⊓ U
  let i := (inf_le_left : V ≤ e.domain)
  let j := homOfLE (inf_le_right : V ≤ U)
  have v : J ≤ p ⁻¹ᵁ V := le_inf e.above k
  let m := e.left.restrict (homOfLE i)
  let n := e.right.restrict (homOfLE i)
  have g : (m.over p v).section₀ = gen a.gen₀ h :=
    (over_narrow e.above e.left i v).trans e.first
  have d : (n.over p v).section₀ = gen b.gen₀ h :=
    (over_narrow e.above e.right i v).trans e.second
  obtain ⟨r,z⟩ := m.at_self.surjective (shrink M j x)
  obtain ⟨u,w⟩ := (homFrame m n).at_self.surjective (shrink (homSheaf M N) j t)
  rw [a.value_scaled h k j v g z.symm,
    (a.hom b).value_scaled h k j v (a.hom_eq b h v g d) w.symm,
    b.value_scaled h k j v d (shrink_evaluation m n j z.symm w.symm)]
  exact map_mul (p.appLE V J v).hom u r
end

section
/-! I, §7.5. Ordinary coefficients evaluate by multiplication, independently of the chosen lift. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} (a : OnFibre p M T) (h : J ≤ T) (k : J ≤ p ⁻¹ᵁ U)
variable [IsClosedImmersion p] (b : OnFibre p N T)

/-- Ordinary Laurent comparison only requires this equation on the
intersection. No base-change assertion for Hom at a node is used. -/
theorem OnFibre.eval (x : Γ(M,U)) (t : Γ(homSheaf M N,U)) :
    b.value h k (localApply M N t (𝟙 U) x) = (a.hom b).value h k t * a.value h k x := by
  apply (basis_lifts _ _ a.ord b.ord).detect (M:=unit Y) h
  intro B i e
  change res i.le (b.value h k (localApply M N t (𝟙 U) x)) =
      res i.le ((a.hom b).value h k t * a.value h k x)
  rw [map_mul,b.value_res h k i,(a.hom b).value_res h k i,a.value_res h k i]
  exact a.local_eval _ _ b x t e
end

section
/-! I, §7.5. An ordinary generator on a principal punctured open is a total section up to a unit there. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} (a : OnFibre p M T) (h : J ≤ T) (k : J ≤ p ⁻¹ᵁ U)
open EPI.Incidence.Coble.TwoWeights.BridgeComparison (surjective_pull)
open EPI.FastChain.Coordinate

theorem OnFibre.value_unit [IsClosedImmersion p] [M.IsQuasicoherent]
    (u : IsAffineOpen U) {r : Γ(Y,p ⁻¹ᵁ U)} (e : J = Y.basicOpen r) :
    ∃ x : Γ(M,U), IsUnit (a.value h k x) := by
  let j := homOfLE k
  obtain ⟨i,t,w⟩ := clear_vector (u.preimage p) r j e (gen a.gen₀ h)
  obtain ⟨x,rfl⟩ := surjective_pull p M U u t
  refine ⟨x,?_⟩
  have v : a.value h k x = baseMap j (r^i) := by
    exact (congrArg (a.coord h) w).trans (a.coord_gen _ _)
  rw [v,map_pow]
  exact (unit_res j r e.le).pow i
end

end
end EPI.FastChain.Overlap
