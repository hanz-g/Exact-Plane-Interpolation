import EPI.ImageInverseChart

/-! Every nonzero zero of the equation is proportional to a parametrized point. The local inverse identities are valid over arbitrary coefficient algebras. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}
  {R S : Type*} [CommRing R] [CommRing S]

def atRing (x : Point K) [Algebra K R] (u : Fin 2 → R) :=
  Marked.triple (algebraMap K R ∘ x) (u 0) (u 1)

theorem atRing_map [Algebra K R] [Algebra K S] (x : Point K) (w : Fin 2 → R) (f : R →ₐ[K] S) :
    (fun i => f (atRing x w i)) = atRing x (fun i => f (w i)) := by
  funext i
  fin_cases i <;> simp [atRing,Marked.triple,Marked.binaryX,Marked.binaryY,
    Marked.binaryZ,map_ofNat]

theorem atRing_self (x : Point K) (a : Fin 2 → K) :
    atRing x a = atPair x a := rfl

theorem atRing_poly (x : Point K) : atRing x (X : Fin 2 → H 2 K) = V x := rfl

theorem atRing_smul [Algebra K R] (x : Point K) (u : Fin 2 → R) (r : R) :
    atRing x (r • u) = r^6 • atRing x u :=
  Marked.homogeneous (algebraMap K R ∘ x) (u 0) (u 1) r

theorem scaled {q : Fin 2 → H 3 K} {r : H 2 K}
    (v : ∀ i, pull x (q i) = r * X i) (i : Fin 3) :
    pull x (atRing x q i) = r^6 * V x i := by
  have b := congrFun (atRing_map x q (pull x)) i
  have e : (fun j => pull x (q j)) = r • (X : Fin 2 → H 2 K) := funext v
  exact b.trans (by rw [e,atRing_smul,atRing_poly,Pi.smul_apply,smul_eq_mul])

theorem chart_relation {q : Fin 2 → H 3 K} {r : H 2 K}
    (v : ∀ i, pull x (q i) = r * X i) (i j : Fin 3) :
    pull x (atRing x q i * X j - atRing x q j * X i) = 0 := by
  rw [map_sub,map_mul,map_mul,scaled v,scaled v,pull_X,pull_X]
  ring

variable [CharZero K]

theorem Equation.local_inverse (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) {q : Fin 2 → H 3 K} (w : InverseChart x P q)
    [Algebra K R] (u : Fin 3 → R) (e : aeval u F = 0) (i j : Fin 3) :
    atRing x (fun k => aeval u (q k)) i * u j =
      atRing x (fun k => aeval u (q k)) j * u i := by
  obtain ⟨_,_,r,v⟩ := w
  obtain ⟨t,h⟩ := (a.criterion o s _).mp (chart_relation v i j)
  have b := congrArg (aeval u) h
  have z := atRing_map x q (aeval u)
  rw [map_sub,map_mul,map_mul,aeval_X,aeval_X,map_mul,e,zero_mul] at b
  rw [← z]
  exact sub_eq_zero.mp b

theorem Equation.surjective (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) (e : eval P F = 0) :
    ∃ u : Fin 2 → K, u ≠ 0 ∧ Parallel P (atPair x u) := by
  by_cases h : OnMark x P
  · obtain ⟨i,b⟩ := h
    obtain ⟨j,r⟩ := branch_ne x (i,false)
    exact ⟨_,fun k => r (congrFun k j),b⟩
  obtain ⟨q,w⟩ := chart a o s e h
  refine ⟨_,w.2.1,Parallel.symm ?_⟩
  exact a.local_inverse o s w P (by rw [aeval_eq_eval,e])

end
end EPI.Incidence.Image
