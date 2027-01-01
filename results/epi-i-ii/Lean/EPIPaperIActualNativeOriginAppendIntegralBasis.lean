import EPIPaperIActualOriginalGentleOriginEvaluationKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Append a genuine generator of the origin fibre to a preceding native integral basis.
The exact previous Cartier-section kernel is the only required geometric input; the image
vanishing and injectivity of multiplication are derived from that exact unique kernel. Thus
the actual pole filtration advances one degree with literal Fin.snoc coefficient readback. -/
namespace EPI.NativeCartierSection
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry BigOperators
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
universe u

private def native_fin_last_pair (R : Type u) (n : ℕ) :
    (Fin (n+1) → R) ≃ (Fin n → R) × R :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => R)).symm.trans (Equiv.prodComm R (Fin n → R))

theorem append_of_unique_kernel
    {A B C R J : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (u : A →+ B) (e : B →+ C) (b : J → A) (s : R → B)
    (hKer : ∀ w, e w = 0 ↔ ∃! q, u q = w)
    (hGen : Function.Bijective (fun r => e (s r)))
    (hB : Function.Bijective b) :
    Function.Bijective (fun q : J × R => u (b q.1) + s q.2) ∧
      ∀ q : J × R, e (u (b q.1) + s q.2) = e (s q.2) := by
  obtain ⟨z,_,hz⟩ := (hKer 0).mp (map_zero e)
  have hu : Function.Injective u := by
    intro a b h
    have hv : u (a-b) = 0 := (map_sub u a b).trans (sub_eq_zero.mpr h)
    exact sub_eq_zero.mp ((hz _ hv).trans (hz 0 (map_zero u)).symm)
  have hVan (a : A) : e (u a) = 0 :=
    (hKer _).mpr ⟨a,rfl,fun q h => hu h⟩
  have hRead (q : J × R) : e (u (b q.1) + s q.2) = e (s q.2) := by
    rw [map_add,hVan,zero_add]
  refine ⟨⟨?_,?_⟩,hRead⟩
  · intro q q' h
    have hr : q.2 = q'.2 := hGen.1
      ((hRead q).symm.trans ((congrArg e h).trans (hRead q')))
    have hb : b q.1 = b q'.1 := by
      apply hu
      have h' : u (b q.1) + s q.2 = u (b q'.1) + s q.2 :=
        h.trans (congrArg (fun t => u (b q'.1) + s t) hr).symm
      exact add_right_cancel h'
    exact Prod.ext (hB.1 hb) hr
  · intro w
    obtain ⟨r,hr⟩ := hGen.2 (e w)
    change e (s r) = e w at hr
    have he : e (w-s r) = 0 := by rw [map_sub,hr,sub_self]
    obtain ⟨q,hq,_⟩ := (hKer _).mp he
    obtain ⟨j,hj⟩ := hB.2 q
    exact ⟨(j,r),(congrArg (fun a : A => u a + s r) hj).trans
      ((congrArg (fun a : B => a + s r) hq).trans (sub_add_cancel _ _))⟩

private theorem native_snoc_scalar_sum
    {R A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (actA : R → A → A) (actB : R → B → B)
    (compat : ∀ r q, f (actA r q) = actB r (f q))
    (n : ℕ) (s : Fin n → A) (w : B) (c : Fin (n+1) → R) :
    (∑ i, actB (c i) ((Fin.snoc (fun i => f (s i)) w : Fin (n+1) → B) i)) =
      f (∑ i : Fin n, actA (c i.castSucc) (s i)) + actB (c (Fin.last n)) w := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,map_sum]
  exact congrArg (fun q : B => q + actB (c (Fin.last n)) w)
    (Finset.sum_congr rfl (fun i _ => (compat (c i.castSucc) (s i)).symm))

theorem native_origin_append_line_basis
    (k : Type u) [Field k] {X : Scheme.{u}}
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤))
    (p : X ⟶ Spec (.of (PowerSeries k))) (O : Spec (.of (PowerSeries k)) ⟶ X)
    (hI : (M.zeroIdealSheaf z).IsEffectiveCartier)
    (hf : IsIso ((M.zeroIdealSheaf z).subschemeι ≫ p))
    (hO : O ≫ p = 𝟙 _) (hk : O.ker = M.zeroIdealSheaf z)
    (n : ℕ) (P : InvertibleSheaf X) (s : Fin n → Γ(P.obj,⊤))
    (w : Γ((M.obj ⊗ P.obj),⊤))
    (hB : Function.Bijective (fun c : Fin n → PowerSeries k =>
      ∑ i, EPI.Incidence.Coble.Hartogs.scalar X p (c i) • s i))
    (hG : Function.Bijective (fun r : PowerSeries k =>
      O.pullbackSections (M.obj ⊗ P.obj) ⊤
        (EPI.Incidence.Coble.Hartogs.scalar X p r • w))) :
    let s' : Fin (n+1) → Γ((M.obj ⊗ P.obj),⊤) :=
      Fin.snoc (fun i => tmulRight (L:=P.obj) M.obj (s i) z) w
    let b' := fun c : Fin (n+1) → PowerSeries k =>
      ∑ i, EPI.Incidence.Coble.Hartogs.scalar X p (c i) • s' i
    Function.Bijective b' ∧
      ∀ c, O.pullbackSections (M.obj ⊗ P.obj) ⊤ (b' c) =
        O.pullbackSections (M.obj ⊗ P.obj) ⊤
          (EPI.Incidence.Coble.Hartogs.scalar X p (c (Fin.last n)) • w) := by
  intro s' b'
  let Q := M.obj ⊗ P.obj
  let R := PowerSeries k
  let scalar := EPI.Incidence.Coble.Hartogs.scalar X p
  let f : Γ(P.obj,⊤) →+ Γ(Q,⊤) := {
    toFun := fun q => tmulRight (L:=P.obj) M.obj q z
    map_zero' := tmulRight_zero M.obj z
    map_add' := fun x y => tmulRight_add M.obj x y z }
  let e : Γ(Q,⊤) →+ Γ((Scheme.Modules.pullback O).obj Q,⊤) :=
    (O.pullbackSections Q ⊤).toAddMonoidHom
  let b : (Fin n → R) → Γ(P.obj,⊤) := fun c => ∑ i, scalar (c i) • s i
  let v : R → Γ(Q,⊤) := fun r => scalar r • w
  have hK (q : Γ(Q,⊤)) : e q = 0 ↔ ∃! x, f x = q :=
    actual_native_cartier_origin_tensor_kernel M P z p O hI hf hO hk q
  have hG' : Function.Bijective (fun r : R => e (v r)) := hG
  have hB' : Function.Bijective b := hB
  obtain ⟨hBij,hRead⟩ := append_of_unique_kernel f e b v hK hG' hB'
  have hExpand (c : Fin (n+1) → R) :
      b' c = f (b (Fin.init c)) + v (c (Fin.last n)) :=
    native_snoc_scalar_sum f
      (fun (r : R) (q : Γ(P.obj,⊤)) => scalar r • q)
      (fun (r : R) (q : Γ(Q,⊤)) => scalar r • q)
      (fun r q => tmulRight_smul M.obj (scalar r) q z) n s w c
  let g : ((Fin n → R) × R) → Γ(Q,⊤) := fun q => f (b q.1) + v q.2
  have hg : Function.Bijective g := hBij
  have hFun : b' = g ∘ native_fin_last_pair R n := funext hExpand
  have hNext : Function.Bijective b' :=
    (congrArg (fun u : (Fin (n+1) → R) → Γ(Q,⊤) => Function.Bijective u) hFun).mpr
      (hg.comp (native_fin_last_pair R n).bijective)
  refine ⟨hNext,?_⟩
  intro c
  change e (b' c) = e (v (c (Fin.last n)))
  exact (congrArg (fun q : Γ(Q,⊤) => e q) (hExpand c)).trans
    (hRead (Fin.init c,c (Fin.last n)))

theorem actual_native_origin_append_integral_basis
    (k : Type u) [Field k] {X : Scheme.{u}}
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤))
    (p : X ⟶ Spec (.of (PowerSeries k))) (O : Spec (.of (PowerSeries k)) ⟶ X)
    (hI : (M.zeroIdealSheaf z).IsEffectiveCartier)
    (hf : IsIso ((M.zeroIdealSheaf z).subschemeι ≫ p))
    (hO : O ≫ p = 𝟙 _) (hk : O.ker = M.zeroIdealSheaf z)
    (n : ℕ) (s : Fin n → Γ((M.objTensorPow n).obj,⊤))
    (w : Γ((M.objTensorPow (n+1)).obj,⊤))
    (hB : Function.Bijective (fun c : Fin n → PowerSeries k =>
      ∑ i, EPI.Incidence.Coble.Hartogs.scalar X p (c i) • s i))
    (hG : Function.Bijective (fun r : PowerSeries k =>
      O.pullbackSections (M.objTensorPow (n+1)).obj ⊤
        (EPI.Incidence.Coble.Hartogs.scalar X p r • w))) :
    let s' : Fin (n+1) → Γ((M.objTensorPow (n+1)).obj,⊤) :=
      Fin.snoc (fun i => tmulRight M.obj (s i) z) w
    let b' := fun c : Fin (n+1) → PowerSeries k =>
      ∑ i, EPI.Incidence.Coble.Hartogs.scalar X p (c i) • s' i
    Function.Bijective b' ∧
      ∀ c, O.pullbackSections (M.objTensorPow (n+1)).obj ⊤ (b' c) =
        O.pullbackSections (M.objTensorPow (n+1)).obj ⊤
          (EPI.Incidence.Coble.Hartogs.scalar X p (c (Fin.last n)) • w) := by
  exact native_origin_append_line_basis k M z p O hI hf hO hk n (M.objTensorPow n) s w hB hG

end
end EPI.NativeCartierSection
