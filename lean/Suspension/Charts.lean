import Mathlib

set_option autoImplicit false

namespace Suspension.Charts

open scoped BigOperators

variable {k : Type*} [Field k]

def chartCount (g b r : ℕ) : ℕ := (g+b-1)*Nat.choose r 2+1

noncomputable def coefficientPolynomial {m : ℕ} (a : Fin m → k) : Polynomial k := by
  classical
  exact Polynomial.ofFn m a

lemma coefficientPolynomial_injective (m : ℕ) :
    Function.Injective (coefficientPolynomial (k := k) (m := m)) := by
  classical
  exact Polynomial.injective_ofFn m

lemma coefficientPolynomial_degree {m : ℕ} (hm : 0 < m) (a : Fin m → k) :
    (coefficientPolynomial a).natDegree ≤ m-1 := by
  classical
  exact Nat.le_pred_of_lt (Polynomial.ofFn_natDegree_lt hm a)

lemma exists_separating_evaluation {m r D : ℕ} (hm : 0 < m)
    (sites : Fin D ↪ k) (hD : (m-1)*Nat.choose r 2 < D)
    (x : Fin r → (Fin m → k)) (hx : Function.Injective x) :
    ∃ i, Function.Injective (fun j => (coefficientPolynomial (x j)).eval (sites i)) := by
  classical
  let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin r)).filter
    (fun p => p.1 < p.2)
  let P : Polynomial k := ∏ p ∈ pairs, (coefficientPolynomial (x p.1) - coefficientPolynomial (x p.2))
  have hpairs : pairs.card = Nat.choose r 2 := by
    simpa [pairs] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin r))))
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    apply sub_ne_zero.mpr
    intro heq
    exact (ne_of_lt hlt) (hx (coefficientPolynomial_injective m heq))
  have hdegree : P.natDegree ≤ (m-1)*Nat.choose r 2 := by
    calc
      P.natDegree ≤ ∑ p ∈ pairs,
          (coefficientPolynomial (x p.1) - coefficientPolynomial (x p.2)).natDegree :=
        Polynomial.natDegree_prod_le pairs _
      _ ≤ ∑ _p ∈ pairs, (m-1) := by
        apply Finset.sum_le_sum
        intro p _hp
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (coefficientPolynomial_degree hm _) (coefficientPolynomial_degree hm _))
      _ = (m-1)*Nat.choose r 2 := by simp [hpairs, Nat.mul_comm]
  by_contra h
  push Not at h
  have heval : ∀ i, P.eval (sites i) = 0 := by
    intro i
    obtain ⟨a,b,heq,hne⟩ := Function.not_injective_iff.mp (h i)
    have hab : a < b ∨ b < a := lt_or_gt_of_ne hne
    rcases hab with hab | hab
    · have hp : (a,b) ∈ pairs := by simp [pairs, hab]
      dsimp [P]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero hp
      simp [Polynomial.eval_sub, heq]
    · have hp : (b,a) ∈ pairs := by simp [pairs, hab]
      dsimp [P]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero hp
      simp [Polynomial.eval_sub, heq]
  apply hP
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P sites.injective heval
    (by simpa using lt_of_le_of_lt hdegree hD)

def zeroIndex {m : ℕ} (hm : 0 < m) : Fin m := ⟨0,hm⟩

noncomputable def tailEvaluation {m : ℕ} (hm : 0 < m) (z : k) (a : Fin m → k) : k :=
  ∑ i ∈ Finset.univ.erase (zeroIndex hm), a i * z^i.val

lemma tailEvaluation_update {m : ℕ} (hm : 0 < m) (z : k) (a : Fin m → k) (v : k) :
    tailEvaluation hm z (Function.update a (zeroIndex hm) v) = tailEvaluation hm z a := by
  classical
  unfold tailEvaluation
  apply Finset.sum_congr rfl
  intro i hi
  have hne := (Finset.mem_erase.mp hi).1
  simp [hne]

lemma coefficientPolynomial_eval {m : ℕ} (hm : 0 < m) (z : k) (a : Fin m → k) :
    (coefficientPolynomial a).eval z = a (zeroIndex hm) + tailEvaluation hm z a := by
  classical
  have heval : (coefficientPolynomial a).eval z = ∑ i, a i * z^i.val := by
    simp [coefficientPolynomial, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  rw [heval, ← Finset.sum_erase_add (Finset.univ : Finset (Fin m))
    (fun i => a i*z^i.val) (Finset.mem_univ (zeroIndex hm))]
  simp [tailEvaluation, zeroIndex, add_comm]

noncomputable def triangularEquiv {m : ℕ} (hm : 0 < m) (z : k) :
    (Fin m → k) ≃ (Fin m → k) := by
  classical
  exact {
    toFun := fun a => Function.update a (zeroIndex hm) (a (zeroIndex hm) + tailEvaluation hm z a)
    invFun := fun a => Function.update a (zeroIndex hm) (a (zeroIndex hm) - tailEvaluation hm z a)
    left_inv := by
      intro a
      ext i
      by_cases hi : i = zeroIndex hm
      · subst i
        simp [tailEvaluation_update]
      · simp [hi]
    right_inv := by
      intro a
      ext i
      by_cases hi : i = zeroIndex hm
      · subst i
        simp [tailEvaluation_update]
      · simp [hi]
  }

noncomputable def splitEquiv (g b : ℕ) :
    (Fin (g+b) → k) ≃ ((Fin g → k) × (Fin b → k)) :=
  (Equiv.piCongrLeft (fun _ : Fin (g+b) => k) finSumFinEquiv).symm.trans
    (Equiv.sumPiEquivProdPi (fun _ : Fin g ⊕ Fin b => k))

noncomputable def evaluationChart (g b : ℕ) (hg : 0 < g) (z : k) :
    (Fin (g+b) → k) ≃ ((Fin g → k) × (Fin b → k)) :=
  (triangularEquiv (by omega : 0 < g+b) z).trans (splitEquiv g b)

lemma evaluationChart_first (g b : ℕ) (hg : 0 < g) (z : k) (a : Fin (g+b) → k) :
    ((evaluationChart g b hg z) a).1 ⟨0,hg⟩ = (coefficientPolynomial a).eval z := by
  classical
  rw [coefficientPolynomial_eval (by omega : 0 < g+b)]
  simp [evaluationChart, splitEquiv, triangularEquiv, zeroIndex]

theorem separating_charts [Fintype k] (g b r : ℕ) (hg : 0 < g) (hb : 0 < b)
    (hq : chartCount g b r ≤ Fintype.card k) :
    ∃ charts : Fin (chartCount g b r) →
        ((Fin (g+b) → k) ≃ ((Fin g → k) × (Fin b → k))),
      ∀ x : Fin r → (Fin (g+b) → k), Function.Injective x →
        ∃ i, Function.Injective (fun j => (charts i (x j)).1) := by
  classical
  obtain ⟨sites⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (chartCount g b r)) ≤ Fintype.card k by simpa using hq)
  refine ⟨fun i => evaluationChart g b hg (sites i), ?_⟩
  intro x hx
  have hm : 0 < g+b := lt_of_lt_of_le hb (Nat.le_add_left b g)
  obtain ⟨i,hi⟩ := exists_separating_evaluation hm sites
    (show (g+b-1)*Nat.choose r 2 < chartCount g b r by simp [chartCount]) x hx
  refine ⟨i, ?_⟩
  intro a b hab
  apply hi
  have hscalar := congrFun hab (⟨0,hg⟩ : Fin g)
  simpa only [evaluationChart_first] using hscalar

end Suspension.Charts
