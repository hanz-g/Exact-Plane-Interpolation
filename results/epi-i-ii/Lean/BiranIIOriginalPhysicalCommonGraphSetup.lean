import BiranIIOriginalFirstPhysicalCommonGraphGoodOpen
import BiranIIOriginalFiniteCommonGraphRingRoster
import BiranIIOriginalCommonGraphParameterAlgRoster

namespace BiranII.OriginalPhysicalCommonGraphSetup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (owns := owns))


open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
universe w'
variable {Marks : ι → Type w'} [Finite (Σ i, Marks i)]
variable [IsSeparated π]
open BiranII.OriginalFirstPhysicalCommonGraphGoodOpen BiranII.OriginalFiniteCommonGraphRingRoster
open BiranII.OriginalCommonGraphParameterAlgRoster BiranII.PointedEtaleGraphRoster
theorem actual_original_physical_common_graph_setup
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (hp := owns i) (π := π) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (hDir : ∀ i, Pairwise (fun a b : Marks i => dir ⟨i,a⟩ ≠ dir ⟨i,b⟩)) :
    ∃ (R : CommRingCat.{u}) (β : CommRingCat.of (Polynomial k) ⟶ R) (r : R ⟶ CommRingCat.of k)
      (b : ∀ a : Σ i, Marks i, CommRingCat.of (A a.1) ⟶ R),
      let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
      let t : R := β.hom Polynomial.X
      ∃ (h0 : Spec.map r ≫ originalGluedCommonParameter (k := k) t = parameterZero (k := k))
        (M : ∀ i, Marks i → Entry i t r.hom),
        Etale (Spec.map β) ∧
        Spec.map β = originalGluedCommonParameter (k := k) t ∧
        Etale (originalGluedCommonParameter (k := k) t) ∧ IsLeftRegular t ∧
        β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) ∧
        (∀ z : k, r.hom (algebraMap k R z) = z) ∧
        (∀ a : Σ i, Marks i, CommRingCat.ofHom (coord a.1).toRingHom ≫ b a =
          CommRingCat.ofHom (coordinateGraphRing (dir a)) ≫ β) ∧
        (∀ a : Σ i, Marks i, b a ≫ r = CommRingCat.ofHom (originalSurfaceAffinePointCoeff
          (v := v a.1) (p := p a.1) (hp := owns a.1) (π := π) (hv := hv a.1)
          (hpk := hbase a.1)).toRingHom) ∧
        (∀ a : Σ i, Marks i, (M a.1 a.2).graph =
          Polynomial.eval₂RingHom (b a).hom t) ∧
        (∀ (a : Σ i, Marks i) (j : Fin 2),
          (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
          (M a.1 a.2).graph Polynomial.X * algebraMap k R (dir a j)) ∧
        let S : Scheme.{u} := Spec R
        let s₀ : ↥S := Spec.map r (⊥ : PrimeSpectrum k)
        ∃ e : Γ(S, ⊤), s₀ ∈ S.basicOpen e ∧
          S.basicOpen e ≤ originalFirstPhysicalSigmaRosterGoodOpen
            (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) t r.hom M h0 := by
  classical
  let ν := Σ i, Marks i
  let _ : Fintype ν := Fintype.ofFinite ν
  let ρ (i : ι) : A i →ₐ[k] k := originalSurfaceAffinePointCoeff
    (v := v i) (p := p i) (hp := owns i) (π := π) (hv := hv i) (hpk := hbase i)
  have hzAxis (a : ν) (j : Fin 2) : ρ a.1 (coord a.1 (MvPolynomial.X j)) = 0 := by
    apply RingHom.mem_ker.mp
    rw [hKer a.1]
    exact Ideal.subset_span ⟨j,rfl⟩
  let _ : ∀ a : ν, Etale (Spec.map (CommRingCat.ofHom (coord a.1).toRingHom)) :=
    fun a => hCoord a.1
  let n := Fintype.card ν
  let e : Fin n ≃ ν := (Fintype.equivFin ν).symm
  let o := parameterZero (k := k)
  let F (a : Fin n) : PointedEtaleOver o :=
    let _ : Etale (Spec.map (CommRingCat.ofHom (coord (e a).1).toRingHom)) := hCoord (e a).1
    pointedOriginalCoordinateGraph (coord (e a).1) (ρ (e a).1) (dir (e a)) (hzAxis (e a))
  let C := commonPointedEtale o n F
  obtain ⟨R,j,z,_hj,_hz,hEt,hβr,b,_hb,hComp,hLabel⟩ :=
    actual_original_finite_common_graph_ring_roster (fun a : ν => A a.1)
      (fun a => coord a.1) (fun a => ρ a.1) dir hzAxis
  let β : CommRingCat.of (Polynomial k) ⟶ R := Spec.preimage (j ≫ C.cover.base)
  let r : R ⟶ CommRingCat.of k := Spec.preimage z
  let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
  let t : R := β.hom Polynomial.X
  obtain ⟨hRead,hEtCommon,hReg,h0,hr,b',hb',hLabel',hAxes⟩ :=
    actual_original_common_graph_parameter_alg_roster (R := ↥R)
      (fun a : ν => A a.1) β hEt r hβr (fun a => coord a.1) (fun a => ρ a.1)
      dir b hComp hLabel
  obtain ⟨M,hM,hAxis,hGood⟩ :=
    actual_original_first_physical_common_graph_roster_good_open
      (R := ↥R) (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
      (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t hReg r.hom h0 hr coord b' dir hDir hKer hLabel' hAxes
  have hGraphs (a : ν) : (M a.1 a.2).graph = Polynomial.eval₂RingHom (b a).hom t := by
    rw [← hb' a]
    exact hM a
  exact ⟨R,β,r,b,h0,M,hEt,hRead,hEtCommon,hReg,hβr,hr,hComp,hLabel,hGraphs,hAxis,hGood⟩

end
end BiranII.OriginalPhysicalCommonGraphSetup
