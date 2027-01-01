import EPINativeCurveResidueWedge
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Tactic.Abel

/-! A nonzero actual residue of a section in a rank-two vector bundle
makes that very section the first vector of a frame on a sufficiently
small affine neighbourhood. The neighbourhood is chosen inside the
supplied open. The proof uses a unit among actual local coordinates,
not a separately chosen section or residue vector. -/
namespace EPI.NativeSectionDeterminant
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

private theorem basisWithFirstOfUnitZero {A : Type u} [CommRing A]
    {V : Type u} [AddCommGroup V] [Module A V]
    (b : Module.Basis (Fin 2) A V) (s : V) (hu : IsUnit (b.repr s 0)) :
    ∃ c : Module.Basis (Fin 2) A V, c 0 = s := by
  classical
  let a := b.coord 0 s
  let d := b.coord 1 s
  have hU : IsUnit a := hu
  obtain ⟨u,he⟩ := hU
  let v : Fin 2 → V := ![s,b 1]
  let L := Fintype.linearCombination A v
  have hL (w : Fin 2 → A) : L w = w 0 • s + w 1 • b 1 := by
    simp [L,Fintype.linearCombination_apply,Fin.sum_univ_two,v]
  have hb₀ : b.coord 0 (b 1) = 0 := by simp [Module.Basis.coord_apply,Module.Basis.repr_self]
  have hb₁ : b.coord 1 (b 1) = 1 := by simp [Module.Basis.coord_apply,Module.Basis.repr_self]
  have h₀ (w : Fin 2 → A) : b.coord 0 (L w) = w 0 * a := by
    simp [hL, (b.coord 0).map_add, (b.coord 0).map_smul, hb₀, a, smul_eq_mul]
  have h₁ (w : Fin 2 → A) : b.coord 1 (L w) = w 0 * d + w 1 := by
    simp [hL, (b.coord 1).map_add, (b.coord 1).map_smul, hb₁, d, smul_eq_mul]
  have hBij : Function.Bijective L := by
    constructor
    · intro p q hpq
      have h : p 0 * a = q 0 * a := (h₀ p).symm.trans ((congrArg (fun x : V => b.coord 0 x) hpq).trans (h₀ q))
      have h' : p 0 * (u : A) = q 0 * (u : A) := by rw [he]; exact h
      have h0 : p 0 = q 0 := by
        calc
          _ = (p 0 * ↑u) * (↑u⁻¹ : A) := by rw [mul_assoc,u.mul_inv,mul_one]
          _ = (q 0 * ↑u) * (↑u⁻¹ : A) := congrArg (fun z : A => z * ↑u⁻¹) h'
          _ = _ := by rw [mul_assoc,u.mul_inv,mul_one]
      have h1 : p 1 = q 1 := by
        have h := (h₁ p).symm.trans ((congrArg (fun x : V => b.coord 1 x) hpq).trans (h₁ q))
        rw [h0] at h
        exact add_left_cancel h
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · intro x
      let c := b.coord 0 x * (↑u⁻¹ : A)
      let p : Fin 2 → A := ![c,b.coord 1 x-c*d]
      have h0 : b.coord 0 (L p) = b.coord 0 x := by
        rw [h₀]
        change (b.coord 0 x * (↑u⁻¹ : A)) * a = b.coord 0 x
        rw [←he,mul_assoc,u.inv_mul,mul_one]
      have h1 : b.coord 1 (L p) = b.coord 1 x := by
        rw [h₁]
        change c*d + (b.coord 1 x-c*d) = b.coord 1 x
        abel
      refine ⟨p,b.repr.injective (Finsupp.ext fun i => ?_)⟩
      fin_cases i
      · exact h0
      · exact h1
  let e := LinearEquiv.ofBijective L hBij
  let c := Module.Basis.ofEquivFun e.symm
  refine ⟨c,?_⟩
  have h : c 0 = e (Pi.single 0 1) :=
    congrFun (Module.Basis.coe_ofEquivFun e.symm) 0
  exact h.trans ((Fintype.linearCombination_apply_single A v 0 1).trans (one_smul A s))

private theorem basisWithFirstOfUnit {A : Type u} [CommRing A]
    {V : Type u} [AddCommGroup V] [Module A V]
    (b : Module.Basis (Fin 2) A V) (s : V) (i : Fin 2) (h : IsUnit (b.repr s i)) :
    ∃ c : Module.Basis (Fin 2) A V, c 0 = s := by
  let c := b.reindex (Equiv.swap i 0)
  have h' : IsUnit (c.repr s 0) := by
    change IsUnit ((b.reindex (Equiv.swap i 0)).repr s 0)
    rw [Module.Basis.repr_reindex_apply]
    simpa using h
  exact basisWithFirstOfUnitZero c s h'

theorem actual_native_section_residue_adapted_affine_basis
    {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf.FixedRank X 2)
    (s : Γ(E.obj.obj,⊤)) (x : X) (W : X.Opens) (hx : x ∈ W)
    (hNZ : (X.fromSpecResidueField x).pullbackSections E.obj.obj ⊤ s ≠ 0) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
      ∃ b : Module.Basis (Fin 2) Γ(X,U) Γ(E.obj.obj,U),
        b 0 = E.obj.obj.presheaf.map U.leTop.op s := by
  classical
  let M := E.obj.obj
  obtain ⟨ι,hι,hcard,V,hxV,t,hlin⟩ := E.obj.exists_bijective_linearCombination x
  let : Fintype ι := hι
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq (hcard.trans (E.rank_apply x))
  let lin (U : X.Opens) (j : U ⟶ V) : (ι → Γ(X,U)) →ₗ[Γ(X,U)] Γ(M,U) :=
    Fintype.linearCombination Γ(X,U) (fun k => M.presheaf.map j.op (t k))
  let ee (U : X.Opens) (j : U ⟶ V) : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] Γ(M,U) :=
    LinearEquiv.ofBijective (lin U j) (hlin U j)
  let B (U : X.Opens) (j : U ⟶ V) : Module.Basis (Fin 2) Γ(X,U) Γ(M,U) :=
    (Module.Basis.ofEquivFun (ee U j).symm).reindex e
  have hB (U : X.Opens) (j : U ⟶ V) (i : Fin 2) :
      B U j i = M.presheaf.map j.op (t (e.symm i)) := by
    change ((Module.Basis.ofEquivFun (ee U j).symm).reindex e) i = _
    rw [Module.Basis.reindex_apply]
    have h := congrFun (Module.Basis.coe_ofEquivFun (ee U j).symm) (e.symm i)
    exact h.trans ((Fintype.linearCombination_apply_single Γ(X,U)
      (fun k => M.presheaf.map j.op (t k)) (e.symm i) 1).trans (one_smul _ _))
  obtain ⟨U,hU,hxU,hUW⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ W ⊓ V from ⟨hx,hxV⟩)
  let j : U ⟶ V := homOfLE (hUW.trans inf_le_right)
  let b := B U j
  let z : Γ(M,U) := M.presheaf.map U.leTop.op s
  let a : Fin 2 → Γ(X,U) := fun i => b.coord i z
  have hSum : z = a 0 • b 0 + a 1 • b 1 := by
    simpa only [a,Module.Basis.coord_apply,Fin.sum_univ_two] using (b.sum_repr z).symm
  let f := X.fromSpecResidueField x
  have hfU : (⊤ : (Spec (X.residueField x)).Opens) ≤ f ⁻¹ᵁ U := (Scheme.fromSpecResidueField_preimage_eq_top x hxU).ge
  let ev := f.pullbackSectionsLE M U ⊤ hfU
  have hEv : ev z ≠ 0 := by
    intro he
    exact hNZ ((f.pullbackSectionsLE_top M s).symm.trans
      ((f.pullbackSectionsLE_map M ⊤ ⊤ f.preimage_top.ge U.leTop hfU s).symm.trans he))
  have hGood : ∃ i : Fin 2, x ∈ X.basicOpen (a i) := by
    by_contra h
    have h0 (i : Fin 2) : (X.evaluation U x hxU) (a i) = 0 :=
      (X.evaluation_eq_zero_iff_notMem_basicOpen x hxU (a i)).mpr (fun hi => h ⟨i,hi⟩)
    have h0' (i : Fin 2) : (f.appLE U ⊤ hfU).hom (a i) = 0 := by
      have hNat := ConcreteCategory.congr_hom (Scheme.fromSpecResidueField_appLE x hxU hfU) (a i)
      exact hNat.trans ((congrArg (Scheme.ΓSpecIso (X.residueField x)).inv.hom (h0 i)).trans
        (map_zero (Scheme.ΓSpecIso (X.residueField x)).inv.hom))
    apply hEv
    calc
      ev z = ev (a 0 • b 0 + a 1 • b 1) := congrArg (fun v : Γ(M,U) => ev v) hSum
      _ = ev (a 0 • b 0) + ev (a 1 • b 1) := ev.map_add _ _
      _ = (f.appLE U ⊤ hfU).hom (a 0) • ev (b 0) +
          (f.appLE U ⊤ hfU).hom (a 1) • ev (b 1) := by
        rw [ev.map_smulₛₗ,ev.map_smulₛₗ]
      _ = 0 := by rw [h0' 0,h0' 1,zero_smul,zero_smul,zero_add]
  obtain ⟨i,hi⟩ := hGood
  let O := X.basicOpen (a i)
  let α : O ⟶ U := homOfLE (X.basicOpen_le (a i))
  let c := B O (α ≫ j)
  have hRest (k : Fin 2) : M.presheaf.map α.op (b k) = c k := by
    calc
      _ = M.presheaf.map α.op (M.presheaf.map j.op (t (e.symm k))) :=
        congrArg (fun u : Γ(M,U) => M.presheaf.map α.op u) (hB U j k)
      _ = M.presheaf.map (α ≫ j).op (t (e.symm k)) := by
        rw [op_comp,Functor.map_comp_apply]
      _ = _ := (hB O (α ≫ j) k).symm
  let z' : Γ(M,O) := M.presheaf.map O.leTop.op s
  let a' : Fin 2 → Γ(X,O) := fun k => X.presheaf.map α.op (a k)
  have hComp : M.presheaf.map α.op z = z' := by
    have hh : U.leTop.op ≫ α.op = O.leTop.op := Subsingleton.elim _ _
    calc
      _ = M.presheaf.map (U.leTop.op ≫ α.op) s := by rw [Functor.map_comp_apply]
      _ = _ := congrArg (fun i : op (⊤ : X.Opens) ⟶ op O => M.presheaf.map i s) hh
  have hSum' : z' = a' 0 • c 0 + a' 1 • c 1 := by
    calc
      _ = M.presheaf.map α.op z := hComp.symm
      _ = M.presheaf.map α.op (a 0 • b 0 + a 1 • b 1) :=
        congrArg (fun t : Γ(M,U) => M.presheaf.map α.op t) hSum
      _ = _ := by rw [map_add (M.presheaf.map α.op).hom,M.map_smul,M.map_smul,hRest 0,hRest 1]
  have hCoord : c.repr z' i = a' i := by
    have heq : c.repr (a' 0 • c 0 + a' 1 • c 1) i = a' i := by
      have hh := congrFun (c.repr_sum_self a') i
      simpa only [Fin.sum_univ_two] using hh
    exact (congrArg (fun z : Γ(M,O) => c.repr z i) hSum').trans heq
  have hUnit : IsUnit (a' i) := X.toRingedSpace.isUnit_res_basicOpen (a i)
  obtain ⟨b',hb'⟩ := basisWithFirstOfUnit c z' i (hCoord.symm ▸ hUnit)
  exact ⟨O,hU.basicOpen _,hi,(X.basicOpen_le (a i)).trans (hUW.trans inf_le_left),b',hb'⟩

end
end EPI.NativeSectionDeterminant
