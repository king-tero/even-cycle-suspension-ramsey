import Mathlib

set_option autoImplicit false

/-!
Noncommutative group products for bipartite incidence models and two-class links.
The finite counting statement concerns ordered tuples, not unordered hyperedges.
-/

namespace Suspension.Product

variable {H : Type*} [Group H]

/-- A bipartite graph on two tagged classes, with no edges inside either class. -/
def bipartiteGraph {P L : Type*} (R : P → L → Prop) : SimpleGraph (P ⊕ L) where
  Adj a b := match a,b with
    | .inl p, .inr l => R p l
    | .inr l, .inl p => R p l
    | _, _ => False
  symm := ⟨by intro a b hab; cases a <;> cases b <;> simp_all⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

def gamma (S : Set H) : SimpleGraph (H ⊕ H) :=
  bipartiteGraph (fun x y => x*y ∈ S)

section Actions

variable {P L : Type*} [MulAction H P] [MulAction H L]

/-- Regularity in the existence-and-uniqueness formulation of the paper. -/
def Regular (H P : Type*) [Group H] [MulAction H P] : Prop :=
  ∀ p q : P, ∃! g : H, g • p=q

lemma orbit_bijective (regular : Regular H P) (p0 : P) :
    Function.Bijective (fun x : H => x • p0) := by
  constructor
  · intro x y hxy
    obtain ⟨g,_,hu⟩ := regular p0 (x • p0)
    exact (hu x rfl).trans (hu y hxy.symm).symm
  · intro p
    obtain ⟨g,hg,_⟩ := regular p0 p
    exact ⟨g,hg⟩

noncomputable def orbitEquiv (regular : Regular H P) (p0 : P) : H ≃ P :=
  Equiv.ofBijective (fun x => x • p0) (orbit_bijective regular p0)

def inverseEquiv : H ≃ H where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv

noncomputable def pointLabel (regular : Regular H P) (p0 : P) : H ≃ P :=
  inverseEquiv.trans (orbitEquiv regular p0)

def incidenceSet (R : P → L → Prop) (p0 : P) (l0 : L) : Set H :=
  {s | R p0 (s • l0)}

lemma incidence_product (R : P → L → Prop)
    (invariant : ∀ (g : H) (p : P) (l : L), R (g • p) (g • l) ↔ R p l)
    (p0 : P) (l0 : L) (x y : H) :
    R (x⁻¹ • p0) (y • l0) ↔ x*y ∈ incidenceSet R p0 l0 := by
  have he := invariant x (x⁻¹ • p0) (y • l0)
  simpa only [smul_smul, mul_inv_cancel, one_smul, incidenceSet, Set.mem_ofPred_eq]
    using he.symm

noncomputable def regularActionIso (R : P → L → Prop)
    (invariant : ∀ (g : H) (p : P) (l : L), R (g • p) (g • l) ↔ R p l)
    (regularP : Regular H P) (regularL : Regular H L) (p0 : P) (l0 : L) :
    gamma (H := H) (incidenceSet (H := H) R p0 l0) ≃g bipartiteGraph R where
  toEquiv := Equiv.sumCongr (pointLabel regularP p0) (orbitEquiv regularL l0)
  map_rel_iff' := by
    intro a b
    cases a with
    | inl x =>
      cases b with
      | inl y => rfl
      | inr y => exact incidence_product R invariant p0 l0 x y
    | inr y =>
      cases b with
      | inl x => exact incidence_product R invariant p0 l0 x y
      | inr x => rfl

end Actions

def absorbLeft (A B : H) : H ≃ H where
  toFun x := A*x*B
  invFun z := A⁻¹*z*B⁻¹
  left_inv := by intro x; simp [mul_assoc]
  right_inv := by intro x; simp [mul_assoc]

def absorbRight (C : H) : H ≃ H where
  toFun y := y*C
  invFun z := z*C⁻¹
  left_inv := by intro x; simp [mul_assoc]
  right_inv := by intro x; simp [mul_assoc]

def sandwichLink (S : Set H) (A B C : H) : SimpleGraph (H ⊕ H) :=
  bipartiteGraph (fun x y => A*x*B*y*C ∈ S)

def sandwichIso (S : Set H) (A B C : H) : sandwichLink S A B C ≃g gamma S where
  toEquiv := Equiv.sumCongr (absorbLeft A B) (absorbRight C)
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;>
      simp [sandwichLink, gamma, bipartiteGraph, absorbLeft, absorbRight, mul_assoc]

/-- Ordered multiplication, with no commutativity assumption. -/
def orderedProd {n : ℕ} (f : Fin n → H) : H := (List.ofFn f).prod

lemma orderedProd_cons {n : ℕ} (x : H) (f : Fin n → H) :
    orderedProd (Fin.cons x f)=x*orderedProd f := by
  simp [orderedProd]

lemma orderedProd_succ {n : ℕ} (f : Fin (n+1) → H) :
    orderedProd f=f 0*orderedProd (fun i => f i.succ) := by
  simp [orderedProd, List.ofFn_succ]

/-- The first coordinate is recovered uniquely from the tail and total product. -/
def admissibleEquiv (S : Set H) (n : ℕ) :
    {f : Fin (n+1) → H // orderedProd f ∈ S} ≃ (Fin n → H) × S where
  toFun f := (fun i => f.val i.succ, ⟨orderedProd f.val, f.property⟩)
  invFun ts := ⟨Fin.cons (ts.2.val*(orderedProd ts.1)⁻¹) ts.1, by
    simp [orderedProd_cons, mul_assoc]⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [orderedProd_succ, mul_assoc]
    · simp
  right_inv := by
    intro ts
    rcases ts with ⟨t,s⟩
    apply Prod.ext
    · funext i
      simp
    · apply Subtype.ext
      simp [orderedProd_cons, mul_assoc]

theorem card_admissible [Finite H] (S : Set H) (n : ℕ) :
    Nat.card {f : Fin (n+1) → H // orderedProd f ∈ S} =
      Nat.card S*(Nat.card H)^n := by
  rw [Nat.card_congr (admissibleEquiv S n), Nat.card_prod, Nat.card_fun, Nat.card_fin]
  exact Nat.mul_comm _ _

theorem card_admissible_of_pos [Finite H] (S : Set H) (r : ℕ) (hr : 0<r) :
    Nat.card {f : Fin r → H // orderedProd f ∈ S} = Nat.card S*(Nat.card H)^(r-1) := by
  cases r with
  | zero => omega
  | succ n => simpa using card_admissible S n

omit [Group H] in
lemma ofFn_update {r : ℕ} (f : Fin r → H) (i : Fin r) (x : H) :
    List.ofFn (Function.update f i x)=(List.ofFn f).set i.val x := by
  simp [List.ofFn_eq_map, (List.nodup_finRange r).map_update]

lemma list_prod_set_two (L : List H) (i j : ℕ) (x y : H)
    (hij : i<j) (hj : j<L.length) :
    ((L.set i x).set j y).prod =
      (L.take i).prod*x*((L.drop (i+1)).take (j-(i+1))).prod*y*(L.drop (j+1)).prod := by
  have hi_take : i<(L.take j).length := by simp only [List.length_take]; omega
  rw [List.prod_set]
  simp only [List.length_set, hj, ↓reduceIte]
  rw [List.take_set, List.prod_set]
  simp only [hi_take, ↓reduceIte]
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
  rw [List.drop_take, List.drop_set_of_lt (by omega)]

def leftFactor {r : ℕ} (base : Fin r → H) (i : Fin r) : H :=
  ((List.ofFn base).take i.val).prod

def middleFactor {r : ℕ} (base : Fin r → H) (i j : Fin r) : H :=
  (((List.ofFn base).drop (i.val+1)).take (j.val-(i.val+1))).prod

def rightFactor {r : ℕ} (base : Fin r → H) (j : Fin r) : H :=
  ((List.ofFn base).drop (j.val+1)).prod

/-- The two free coordinates occur in their original order, at arbitrary indices. -/
theorem orderedProd_update_two {r : ℕ} (base : Fin r → H)
    (i j : Fin r) (hij : i<j) (x y : H) :
    orderedProd (Function.update (Function.update base i x) j y)=
      leftFactor base i*x*middleFactor base i j*y*rightFactor base j := by
  unfold orderedProd leftFactor middleFactor rightFactor
  rw [ofFn_update, ofFn_update]
  exact list_prod_set_two (List.ofFn base) i.val j.val x y hij (by simp)

theorem orderedProd_of_fixed {r : ℕ} (base f : Fin r → H)
    (i j : Fin r) (hij : i<j)
    (hfixed : ∀ k, k ≠ i → k ≠ j → f k=base k) :
    orderedProd f=leftFactor base i*f i*middleFactor base i j*f j*rightFactor base j := by
  have he : f=Function.update (Function.update base i (f i)) j (f j) := by
    funext k
    by_cases hkj : k=j
    · subst k
      simp
    · by_cases hki : k=i
      · subst k
        simp [hij.ne]
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki, hfixed k hki hkj]
  calc
    orderedProd f=orderedProd (Function.update (Function.update base i (f i)) j (f j)) :=
      congrArg orderedProd he
    _=leftFactor base i*f i*middleFactor base i j*f j*rightFactor base j :=
      orderedProd_update_two base i j hij (f i) (f j)

def tupleLink {r : ℕ} (S : Set H) (base : Fin r → H) (i j : Fin r) :
    SimpleGraph (H ⊕ H) :=
  bipartiteGraph (fun x y => orderedProd (Function.update (Function.update base i x) j y) ∈ S)

lemma tupleLink_eq_sandwich {r : ℕ} (S : Set H) (base : Fin r → H)
    (i j : Fin r) (hij : i<j) :
    tupleLink S base i j=sandwichLink S (leftFactor base i)
      (middleFactor base i j) (rightFactor base j) := by
  ext a b
  cases a <;> cases b <;>
    simp [tupleLink, sandwichLink, bipartiteGraph, orderedProd_update_two base i j hij]

/-- Every nonempty two-class product link is isomorphic to the same bipartite graph. -/
def tupleLinkIso {r : ℕ} (S : Set H) (base : Fin r → H)
    (i j : Fin r) (hij : i<j) : tupleLink S base i j ≃g gamma S := by
  rw [tupleLink_eq_sandwich S base i j hij]
  exact sandwichIso S (leftFactor base i) (middleFactor base i j) (rightFactor base j)

theorem tupleLink_free {V : Type*} (F : SimpleGraph V) {r : ℕ}
    (S : Set H) (base : Fin r → H) (i j : Fin r) (hij : i<j)
    (hfree : ¬ SimpleGraph.IsContained F (gamma S)) :
    ¬ SimpleGraph.IsContained F (tupleLink S base i j) := by
  intro hcopy
  exact hfree (hcopy.trans ⟨(tupleLinkIso S base i j hij).toCopy⟩)

end Suspension.Product
