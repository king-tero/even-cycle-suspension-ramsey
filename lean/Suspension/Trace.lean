import Mathlib

set_option autoImplicit false

namespace Suspension.Trace

open Matrix Polynomial

noncomputable section

variable {K : Type*} [Field K]

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev PolyMat (K : Type*) [Semiring K] := Matrix (Fin 2) (Fin 2) (Polynomial K)

/-- Constant upper unipotent matrix. -/
def upper (a : K) : PolyMat K := !![1, C a; 0, 1]

/-- Lower unipotent matrix with polynomial parameter. -/
def lower (b : K) : PolyMat K := !![1, 0; C b * X, 1]

def factor (a b : K) : PolyMat K := upper a * lower b

def leading (a b : K) : Mat K := !![a * b, 0; b, 0]

def constant (a : K) : Mat K := !![1, a; 0, 1]

def word (l : List (K × K)) : PolyMat K :=
  (l.map fun p => factor p.1 p.2).prod

@[simp] theorem word_nil : word ([] : List (K × K)) = 1 := rfl

@[simp] theorem word_cons (p : K × K) (l : List (K × K)) :
    word (p :: l) = factor p.1 p.2 * word l := rfl

theorem factor_poly (a b : K) :
    matPolyEquiv (factor a b) =
      C (constant a) + C (leading a b) * X := by
  apply matPolyEquiv.symm.injective
  simp only [AlgEquiv.symm_apply_apply, map_add, map_mul,
    matPolyEquiv_symm_C, matPolyEquiv_symm_X]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [factor, upper, lower, constant, leading, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal]
  simp only [mul_assoc, Polynomial.coeff_C_mul]

theorem factor_natDegree_le (a b : K) :
    (matPolyEquiv (factor a b)).natDegree ≤ 1 := by
  rw [factor_poly]
  calc
    _ ≤ max (C (constant a)).natDegree (C (leading a b) * X).natDegree :=
      Polynomial.natDegree_add_le _ _
    _ ≤ 1 := by
      apply max_le
      · simp
      · exact (Polynomial.natDegree_mul_le).trans (by simp)

@[simp] theorem factor_coeff_one (a b : K) :
    (matPolyEquiv (factor a b)).coeff 1 = leading a b := by
  rw [factor_poly]
  simp

theorem word_top_coeff (l : List (K × K)) :
    (matPolyEquiv (word l)).coeff l.length =
      (l.map fun p => leading p.1 p.2).prod := by
  have hw : matPolyEquiv (word l) =
      (l.map fun p => matPolyEquiv (factor p.1 p.2)).prod := by
    simp [word, map_list_prod, Function.comp_def]
  rw [hw]
  have hc := Polynomial.coeff_list_prod_of_natDegree_le
    (l.map fun p => matPolyEquiv (factor p.1 p.2)) 1 (by
      intro f hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      exact factor_natDegree_le p.1 p.2)
  simpa only [List.length_map, Nat.mul_one, List.map_map, Function.comp_def,
    factor_coeff_one] using hc

@[simp] theorem leading_zero_zero (a b : K) : leading a b 0 0 = a * b := rfl
@[simp] theorem leading_zero_one (a b : K) : leading a b 0 1 = 0 := rfl
@[simp] theorem leading_one_zero (a b : K) : leading a b 1 0 = b := rfl
@[simp] theorem leading_one_one (a b : K) : leading a b 1 1 = 0 := rfl

theorem leading_product_entry_zero_zero (l : List (K × K)) :
    ((l.map fun p => leading p.1 p.2).prod) 0 0 =
      (l.map fun p => p.1 * p.2).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two,
      leading_zero_zero, leading_zero_one, zero_mul, add_zero]
    rw [ih]

theorem leading_product_entry_zero_one (l : List (K × K)) :
    ((l.map fun p => leading p.1 p.2).prod) 0 1 = 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two,
      leading_zero_zero, leading_zero_one, zero_mul, add_zero]
    rw [ih, mul_zero]

theorem leading_product_trace (p : K × K) (l : List (K × K)) :
    Matrix.trace (((p :: l).map fun q => leading q.1 q.2).prod) =
      ((p :: l).map fun q => q.1 * q.2).prod := by
  rw [Matrix.trace_fin_two]
  simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two,
    leading_zero_zero, leading_zero_one, leading_one_zero, leading_one_one,
    zero_mul, add_zero, leading_product_entry_zero_zero,
    leading_product_entry_zero_one, mul_zero]

theorem trace_word_top_coeff (p : K × K) (l : List (K × K)) :
    (Matrix.trace (word (p :: l))).coeff (p :: l).length =
      ((p :: l).map fun q => q.1 * q.2).prod := by
  have hw := word_top_coeff (p :: l)
  have h00 := congrArg (fun M : Mat K => M 0 0) hw
  have h11 := congrArg (fun M : Mat K => M 1 1) hw
  rw [Matrix.trace_fin_two, Polynomial.coeff_add]
  simp only [matPolyEquiv_coeff_apply] at h00 h11
  rw [h00, h11]
  simpa only [Matrix.trace_fin_two] using leading_product_trace p l

theorem factor_det (a b : K) : Matrix.det (factor a b) = 1 := by
  simp [factor, upper, lower, Matrix.det_fin_two]

theorem word_det (l : List (K × K)) : Matrix.det (word l) = 1 := by
  induction l with
  | nil => simp
  | cons p l ih => simp [word_cons, Matrix.det_mul, factor_det, ih]

/-- The determinant-one trace identity, in every characteristic. -/
theorem trace_sub_two (M : PolyMat K) (hdet : Matrix.det M = 1) :
    Matrix.trace M - 2 = - Matrix.det (M - 1) := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hdet
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply]
  linear_combination hd

theorem trace_word_sub_two_top_coeff (p : K × K) (l : List (K × K)) :
    (Matrix.trace (word (p :: l)) - 2).coeff (p :: l).length =
      ((p :: l).map fun q => q.1 * q.2).prod := by
  rw [Polynomial.coeff_sub, trace_word_top_coeff]
  simp

theorem trace_word_sub_two_top_coeff_ne_zero
    (p : K × K) (l : List (K × K))
    (hnz : ∀ q ∈ p :: l, q.1 ≠ 0 ∧ q.2 ≠ 0) :
    (Matrix.trace (word (p :: l)) - 2).coeff (p :: l).length ≠ 0 := by
  rw [trace_word_sub_two_top_coeff]
  apply List.prod_ne_zero
  intro hz
  obtain ⟨q, hq, hzero⟩ := List.mem_map.mp hz
  exact mul_ne_zero (hnz q hq).1 (hnz q hq).2 hzero

theorem trace_word_not_divisible
    (p : K × K) (l : List (K × K)) (n : ℕ)
    (hnz : ∀ q ∈ p :: l, q.1 ≠ 0 ∧ q.2 ≠ 0)
    (hlen : (p :: l).length < n) :
    ¬ (X : Polynomial K) ^ n ∣ Matrix.trace (word (p :: l)) - 2 := by
  intro hd
  exact trace_word_sub_two_top_coeff_ne_zero p l hnz
    ((Polynomial.X_pow_dvd_iff.mp hd) _ hlen)

theorem trace_vanishing_of_entry_orders
    (M : PolyMat K) (hdet : Matrix.det M = 1)
    (a b c d n : ℕ)
    (h00 : (X : Polynomial K)^a ∣ (M - 1) 0 0)
    (h01 : (X : Polynomial K)^b ∣ (M - 1) 0 1)
    (h10 : (X : Polynomial K)^c ∣ (M - 1) 1 0)
    (h11 : (X : Polynomial K)^d ∣ (M - 1) 1 1)
    (had : n ≤ a + d) (hbc : n ≤ b + c) :
    (X : Polynomial K)^n ∣ Matrix.trace M - 2 := by
  rw [trace_sub_two M hdet]
  apply dvd_neg.mpr
  rw [Matrix.det_fin_two]
  apply dvd_sub
  · exact (pow_dvd_pow X had).trans (by
      simpa only [pow_add] using mul_dvd_mul h00 h11)
  · exact (pow_dvd_pow X hbc).trans (by
      simpa only [pow_add] using mul_dvd_mul h01 h10)

theorem word_not_identity_mod_odd
    (p : K × K) (l : List (K × K)) (m : ℕ)
    (hnz : ∀ q ∈ p :: l, q.1 ≠ 0 ∧ q.2 ≠ 0)
    (hlen : (p :: l).length ≤ 2 * m - 1) (hm : 0 < m) :
    ¬ ∀ i j, (X : Polynomial K)^m ∣ (word (p :: l) - 1) i j := by
  intro h
  have hv := trace_vanishing_of_entry_orders (word (p :: l)) (word_det _)
    m m m m (2*m) (h 0 0) (h 0 1) (h 1 0) (h 1 1)
    (by omega) (by omega)
  exact trace_word_not_divisible p l (2*m) hnz (by omega) hv

theorem word_not_central_mod_even
    (p : K × K) (l : List (K × K)) (m : ℕ)
    (hnz : ∀ q ∈ p :: l, q.1 ≠ 0 ∧ q.2 ≠ 0)
    (hlen : (p :: l).length ≤ 2 * m)
    (h00 : (X : Polynomial K)^(m+1) ∣ (word (p :: l) - 1) 0 0)
    (h10 : (X : Polynomial K)^(m+1) ∣ (word (p :: l) - 1) 1 0)
    (h11 : (X : Polynomial K)^(m+1) ∣ (word (p :: l) - 1) 1 1)
    (h01 : (X : Polynomial K)^m ∣ (word (p :: l) - 1) 0 1) : False := by
  have hv := trace_vanishing_of_entry_orders (word (p :: l)) (word_det _)
    (m+1) m (m+1) (m+1) (2*m+1) h00 h01 h10 h11
    (by omega) (by omega)
  exact trace_word_not_divisible p l (2*m+1) hnz (by omega) hv

theorem word_natDegree_le (l : List (K × K)) :
    (matPolyEquiv (word l)).natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [word_cons, map_mul]
    calc
      _ ≤ (matPolyEquiv (factor p.1 p.2)).natDegree +
          (matPolyEquiv (word l)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + l.length := Nat.add_le_add (factor_natDegree_le _ _) ih
      _ = (p :: l).length := by simp [Nat.add_comm]

theorem trace_word_natDegree_le (l : List (K × K)) :
    (Matrix.trace (word l)).natDegree ≤ l.length := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt
    ((word_natDegree_le l).trans_lt hn)
  have h00 := congrArg (fun M : Mat K => M 0 0) hz
  have h11 := congrArg (fun M : Mat K => M 1 1) hz
  simp only [matPolyEquiv_coeff_apply, Matrix.zero_apply] at h00 h11
  rw [Matrix.trace_fin_two, Polynomial.coeff_add, h00, h11, zero_add]

theorem trace_word_sub_two_natDegree
    (p : K × K) (l : List (K × K))
    (hnz : ∀ q ∈ p :: l, q.1 ≠ 0 ∧ q.2 ≠ 0) :
    (Matrix.trace (word (p :: l)) - 2).natDegree = (p :: l).length := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (trace_word_natDegree_le _) (by simp))
  · exact trace_word_sub_two_top_coeff_ne_zero p l hnz

theorem trace_word_sub_two_leadingCoeff
    (p : K × K) (l : List (K × K))
    (hnz : ∀ q ∈ p :: l, q.1 ≠ 0 ∧ q.2 ≠ 0) :
    (Matrix.trace (word (p :: l)) - 2).leadingCoeff =
      ((p :: l).map fun q => q.1 * q.2).prod := by
  rw [Polynomial.leadingCoeff, trace_word_sub_two_natDegree p l hnz,
    trace_word_sub_two_top_coeff]

@[simp] theorem upper_mul (a b : K) : upper a * upper b = upper (a+b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp] theorem upper_zero : upper (0 : K) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper]

@[simp] theorem lower_mul (a b : K) : lower a * lower b = lower (a+b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two]
  ring

@[simp] theorem lower_zero : lower (0 : K) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lower]

/-- The polynomial letter s(x) in the suspension construction. -/
def letter (x : K) : PolyMat K := upper x * lower (-x)

def letterInverse (x : K) : PolyMat K := lower x * upper (-x)

theorem letter_mul_inverse (x : K) : letter x * letterInverse x = 1 := by
  simp only [letter, letterInverse, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lower (-x)), lower_mul, neg_add_cancel,
    lower_zero, one_mul, upper_mul, add_neg_cancel, upper_zero]

theorem inverse_mul_letter (x : K) : letterInverse x * letter x = 1 := by
  simp only [letter, letterInverse, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (upper (-x)), upper_mul, neg_add_cancel,
    upper_zero, one_mul, lower_mul, add_neg_cancel, lower_zero]

/-- Alternating product of letters and their explicit inverses. -/
def alternatingWord (l : List (K × K)) : PolyMat K :=
  (l.map fun p => letter p.1 * letterInverse p.2).prod

@[simp] theorem alternatingWord_nil :
    alternatingWord ([] : List (K × K)) = 1 := rfl

@[simp] theorem alternatingWord_cons (p : K × K) (l : List (K × K)) :
    alternatingWord (p :: l) =
      (letter p.1 * letterInverse p.2) * alternatingWord l := rfl

def lastLabel (previous : K) : List (K × K) → K
  | [] => previous
  | p :: l => lastLabel p.2 l

def differences (previous : K) : List (K × K) → List (K × K)
  | [] => []
  | p :: l => (p.1 - previous, p.2 - p.1) :: differences p.2 l

def AdmissibleFrom (previous : K) : List (K × K) → Prop
  | [] => True
  | p :: l => p.1 ≠ previous ∧ p.2 ≠ p.1 ∧ AdmissibleFrom p.2 l

theorem differences_length (previous : K) (l : List (K × K)) :
    (differences previous l).length = l.length := by
  induction l generalizing previous with
  | nil => rfl
  | cons p l ih => simpa [differences] using ih p.2

theorem differences_nonzero (previous : K) (l : List (K × K))
    (hadm : AdmissibleFrom previous l) :
    ∀ q ∈ differences previous l, q.1 ≠ 0 ∧ q.2 ≠ 0 := by
  induction l generalizing previous with
  | nil => simp [differences]
  | cons p l ih =>
    rcases hadm with ⟨hx, hy, ht⟩
    simp only [differences, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨sub_ne_zero.mpr hx, sub_ne_zero.mpr hy⟩, ih p.2 ht⟩

theorem pair_conjugation_step (previous x y : K) :
    upper (-previous) * (letter x * letterInverse y) =
      factor (x-previous) (y-x) * upper (-y) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, letter, letterInverse, factor,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem alternating_conjugation (previous : K) (l : List (K × K)) :
    upper (-previous) * alternatingWord l * upper (lastLabel previous l) =
      word (differences previous l) := by
  induction l generalizing previous with
  | nil => simp [lastLabel, differences]
  | cons p l ih =>
    simp only [alternatingWord_cons, lastLabel, differences, word_cons]
    calc
      _ = (upper (-previous) * (letter p.1 * letterInverse p.2)) *
          (alternatingWord l * upper (lastLabel p.2 l)) := by noncomm_ring
      _ = (factor (p.1-previous) (p.2-p.1) * upper (-p.2)) *
          (alternatingWord l * upper (lastLabel p.2 l)) := by
        rw [pair_conjugation_step]
      _ = factor (p.1-previous) (p.2-p.1) *
          (upper (-p.2) * alternatingWord l * upper (lastLabel p.2 l)) := by
        noncomm_ring
      _ = _ := by rw [ih]

theorem trace_upper_conjugation (M : PolyMat K) (a : K) :
    Matrix.trace (upper (-a) * M * upper a) = Matrix.trace M := by
  rw [Matrix.trace_mul_cycle, upper_mul, add_neg_cancel, upper_zero, one_mul]

theorem alternating_trace (p : K × K) (l : List (K × K)) :
    Matrix.trace (alternatingWord (p :: l)) =
      Matrix.trace (word (differences (lastLabel p.2 l) (p :: l))) := by
  have hc := alternating_conjugation (lastLabel p.2 l) (p :: l)
  rw [show lastLabel (lastLabel p.2 l) (p :: l) = lastLabel p.2 l from rfl] at hc
  rw [← hc, trace_upper_conjugation]

theorem letter_det (x : K) : Matrix.det (letter x) = 1 := by
  simp [letter, upper, lower, Matrix.det_fin_two]

theorem letterInverse_det (x : K) : Matrix.det (letterInverse x) = 1 := by
  simp [letterInverse, upper, lower, Matrix.det_fin_two]
  ring

theorem alternating_det (l : List (K × K)) :
    Matrix.det (alternatingWord l) = 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp [alternatingWord_cons, letter_det, letterInverse_det, ih]

/-- Successive labels differ, including the last-to-first pair. -/
def CyclicallyAdmissible (p : K × K) (l : List (K × K)) : Prop :=
  AdmissibleFrom (lastLabel p.2 l) (p :: l)

theorem alternating_trace_sub_two_top_coeff (p : K × K) (l : List (K × K)) :
    (Matrix.trace (alternatingWord (p :: l)) - 2).coeff (p :: l).length =
      ((differences (lastLabel p.2 l) (p :: l)).map fun q => q.1 * q.2).prod := by
  rw [alternating_trace, ← differences_length (lastLabel p.2 l) (p :: l)]
  exact trace_word_sub_two_top_coeff _ _

theorem alternating_trace_sub_two_top_coeff_ne_zero
    (p : K × K) (l : List (K × K)) (hadm : CyclicallyAdmissible p l) :
    (Matrix.trace (alternatingWord (p :: l)) - 2).coeff (p :: l).length ≠ 0 := by
  rw [alternating_trace_sub_two_top_coeff]
  apply List.prod_ne_zero
  intro hz
  obtain ⟨q, hq, hzero⟩ := List.mem_map.mp hz
  have hqz := differences_nonzero (lastLabel p.2 l) (p :: l) hadm q hq
  exact mul_ne_zero hqz.1 hqz.2 hzero

theorem alternating_trace_sub_two_natDegree
    (p : K × K) (l : List (K × K)) (hadm : CyclicallyAdmissible p l) :
    (Matrix.trace (alternatingWord (p :: l)) - 2).natDegree = (p :: l).length := by
  rw [alternating_trace]
  have hnz := differences_nonzero (lastLabel p.2 l) (p :: l) hadm
  rw [← differences_length (lastLabel p.2 l) (p :: l)]
  exact trace_word_sub_two_natDegree _ _ hnz

theorem alternating_trace_sub_two_leadingCoeff
    (p : K × K) (l : List (K × K)) (hadm : CyclicallyAdmissible p l) :
    (Matrix.trace (alternatingWord (p :: l)) - 2).leadingCoeff =
      ((differences (lastLabel p.2 l) (p :: l)).map fun q => q.1 * q.2).prod := by
  rw [Polynomial.leadingCoeff, alternating_trace_sub_two_natDegree p l hadm,
    alternating_trace_sub_two_top_coeff]

theorem alternating_trace_not_divisible
    (p : K × K) (l : List (K × K)) (n : ℕ)
    (hadm : CyclicallyAdmissible p l) (hlen : (p :: l).length < n) :
    ¬ (X : Polynomial K)^n ∣ Matrix.trace (alternatingWord (p :: l)) - 2 := by
  intro hd
  exact alternating_trace_sub_two_top_coeff_ne_zero p l hadm
    ((Polynomial.X_pow_dvd_iff.mp hd) _ hlen)

/-- No odd truncation can turn an admissible alternating word into the identity. -/
theorem alternating_not_identity_mod_odd
    (p : K × K) (l : List (K × K)) (m : ℕ)
    (hadm : CyclicallyAdmissible p l)
    (hlen : (p :: l).length ≤ 2*m-1) (hm : 0 < m) :
    ¬ ∀ i j, (X : Polynomial K)^m ∣
      (alternatingWord (p :: l) - 1) i j := by
  intro h
  have hv := trace_vanishing_of_entry_orders (alternatingWord (p :: l))
    (alternating_det _) m m m m (2*m)
    (h 0 0) (h 0 1) (h 1 0) (h 1 1) (by omega) (by omega)
  exact alternating_trace_not_divisible p l (2*m) hadm (by omega) hv

/-- The even truncation cannot enter its distinguished upper central subgroup. -/
theorem alternating_not_central_mod_even
    (p : K × K) (l : List (K × K)) (m : ℕ)
    (hadm : CyclicallyAdmissible p l)
    (hlen : (p :: l).length ≤ 2*m)
    (h00 : (X : Polynomial K)^(m+1) ∣ (alternatingWord (p :: l) - 1) 0 0)
    (h10 : (X : Polynomial K)^(m+1) ∣ (alternatingWord (p :: l) - 1) 1 0)
    (h11 : (X : Polynomial K)^(m+1) ∣ (alternatingWord (p :: l) - 1) 1 1)
    (h01 : (X : Polynomial K)^m ∣ (alternatingWord (p :: l) - 1) 0 1) : False := by
  have hv := trace_vanishing_of_entry_orders (alternatingWord (p :: l))
    (alternating_det _) (m+1) m (m+1) (m+1) (2*m+1)
    h00 h01 h10 h11 (by omega) (by omega)
  exact alternating_trace_not_divisible p l (2*m+1) hadm (by omega) hv

def truncationIdeal (m : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(X : Polynomial K)^m}

def reduceMatrix (m : ℕ) (M : PolyMat K) :
    Mat ((Polynomial K) ⧸ truncationIdeal m) :=
  M.map (Ideal.Quotient.mk (truncationIdeal m))

theorem reduceMatrix_eq_iff (m : ℕ) (M N : PolyMat K) :
    reduceMatrix m M = reduceMatrix m N ↔
      ∀ i j, (X : Polynomial K)^m ∣ (M-N) i j := by
  constructor
  · intro h i j
    have he := congrArg (fun A : Mat ((Polynomial K) ⧸ truncationIdeal m) => A i j) h
    change Ideal.Quotient.mk (truncationIdeal m) (M i j) =
      Ideal.Quotient.mk (truncationIdeal m) (N i j) at he
    have hm : M i j - N i j ∈ truncationIdeal (K := K) m :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := truncationIdeal m) (M i j) (N i j)).mp he
    exact Ideal.mem_span_singleton.mp hm
  · intro h
    apply Matrix.ext
    intro i j
    change Ideal.Quotient.mk (truncationIdeal m) (M i j) =
      Ideal.Quotient.mk (truncationIdeal m) (N i j)
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := truncationIdeal m) (M i j) (N i j)).mpr
    exact Ideal.mem_span_singleton.mpr (h i j)

@[simp] theorem reduceMatrix_one (m : ℕ) :
    reduceMatrix (K := K) m 1 = 1 := by
  simp [reduceMatrix]

/-- Actual reduction to the polynomial quotient is nontrivial in the odd case. -/
theorem alternating_reduction_ne_one
    (p : K × K) (l : List (K × K)) (m : ℕ)
    (hadm : CyclicallyAdmissible p l)
    (hlen : (p :: l).length ≤ 2*m-1) (hm : 0 < m) :
    reduceMatrix m (alternatingWord (p :: l)) ≠ 1 := by
  intro heq
  apply alternating_not_identity_mod_odd p l m hadm hlen hm
  apply (reduceMatrix_eq_iff m _ 1).mp
  simpa using heq

/-- Representative of the upper central subgroup before reduction. -/
def upperCentralRepresentative (m : ℕ) (c : K) : PolyMat K :=
  !![1, C c * X^m; 0, 1]

theorem alternating_reduction_ne_upperCentral
    (p : K × K) (l : List (K × K)) (m : ℕ) (c : K)
    (hadm : CyclicallyAdmissible p l) (hlen : (p :: l).length ≤ 2*m) :
    reduceMatrix (m+1) (alternatingWord (p :: l)) ≠
      reduceMatrix (m+1) (upperCentralRepresentative m c) := by
  intro heq
  have hd := (reduceMatrix_eq_iff (m+1) _ _).mp heq
  have h00 : (X : Polynomial K)^(m+1) ∣
      (alternatingWord (p :: l)-1) 0 0 := by
    simpa [upperCentralRepresentative, Matrix.sub_apply] using hd 0 0
  have h10 : (X : Polynomial K)^(m+1) ∣
      (alternatingWord (p :: l)-1) 1 0 := by
    simpa [upperCentralRepresentative, Matrix.sub_apply] using hd 1 0
  have h11 : (X : Polynomial K)^(m+1) ∣
      (alternatingWord (p :: l)-1) 1 1 := by
    simpa [upperCentralRepresentative, Matrix.sub_apply] using hd 1 1
  have h01 : (X : Polynomial K)^m ∣
      (alternatingWord (p :: l)-1) 0 1 := by
    have hp : (X : Polynomial K)^m ∣
        (alternatingWord (p :: l)-upperCentralRepresentative m c) 0 1 :=
      (pow_dvd_pow X (Nat.le_succ m)).trans (hd 0 1)
    have hterm : (X : Polynomial K)^m ∣ C c * X^m :=
      ⟨C c, by ring⟩
    have hs : (alternatingWord (p :: l)-1) 0 1 =
        (alternatingWord (p :: l)-upperCentralRepresentative m c) 0 1 + C c*X^m := by
      simp [upperCentralRepresentative, Matrix.sub_apply]
    rw [hs]
    exact dvd_add hp hterm
  exact alternating_not_central_mod_even p l m hadm hlen h00 h10 h11 h01

theorem letter_injective : Function.Injective (letter (K := K)) := by
  intro x y h
  have he := congrArg (fun M : PolyMat K => (M 0 1).coeff 0) h
  simpa [letter, upper, lower, Matrix.mul_apply, Fin.sum_univ_two] using he

section GroupCycles

variable {G : Type*} [Group G]

def groupAlternatingProduct (l : List (G × G)) : G :=
  (l.map fun p => p.1 * p.2⁻¹).prod

@[simp] theorem groupAlternatingProduct_nil :
    groupAlternatingProduct ([] : List (G × G)) = 1 := rfl

@[simp] theorem groupAlternatingProduct_cons (p : G × G) (l : List (G × G)) :
    groupAlternatingProduct (p :: l) = p.1 * p.2⁻¹ * groupAlternatingProduct l := rfl

/-- Each step records a right vertex and the next left vertex. -/
def cycleEdgePairs (left : G) : List (G × G) → List (G × G)
  | [] => []
  | p :: l => (left * p.1, p.2 * p.1) :: cycleEdgePairs p.2 l

def lastLeftVertex (left : G) : List (G × G) → G
  | [] => left
  | p :: l => lastLeftVertex p.2 l

theorem cycleEdgePairs_product (left : G) (l : List (G × G)) :
    groupAlternatingProduct (cycleEdgePairs left l) =
      left * (lastLeftVertex left l)⁻¹ := by
  induction l generalizing left with
  | nil => simp [cycleEdgePairs, lastLeftVertex]
  | cons p l ih =>
    rw [cycleEdgePairs, groupAlternatingProduct_cons, ih]
    simp only [lastLeftVertex]
    group

/-- A closed bipartite group walk gives the alternating identity. -/
theorem closed_cycle_product (left : G) (l : List (G × G))
    (hclose : lastLeftVertex left l = left) :
    groupAlternatingProduct (cycleEdgePairs left l) = 1 := by
  rw [cycleEdgePairs_product, hclose, mul_inv_cancel]

theorem labels_ne_of_left_vertices_ne
    {A : Type*} (label : A → G) (x y : A) (left next right : G)
    (hleft : left ≠ next)
    (hx : label x = left * right) (hy : label y = next * right) : x ≠ y := by
  intro hxy
  subst y
  exact hleft (mul_right_cancel (hx.symm.trans hy))

theorem labels_ne_of_right_vertices_ne
    {A : Type*} (label : A → G) (x y : A) (left right next : G)
    (hright : right ≠ next)
    (hx : label x = left * right) (hy : label y = left * next) : x ≠ y := by
  intro hxy
  subst y
  exact hright (mul_left_cancel (hx.symm.trans hy))

end GroupCycles

theorem alternating_ne_one
    (p : K × K) (l : List (K × K)) (hadm : CyclicallyAdmissible p l) :
    alternatingWord (p :: l) ≠ 1 := by
  intro heq
  have hnz := alternating_trace_sub_two_top_coeff_ne_zero p l hadm
  simp [heq] at hnz

theorem reduced_letter_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (fun x : K => reduceMatrix m (letter x)) := by
  intro x y h
  have hd := (reduceMatrix_eq_iff m (letter x) (letter y)).mp h 0 1
  have hz := (Polynomial.X_pow_dvd_iff.mp hd) 0 hm
  have hs : x - y = 0 := by
    simpa [letter, upper, lower, Matrix.mul_apply, Fin.sum_univ_two] using hz
  exact sub_eq_zero.mp hs

def letterUnit (x : K) : (PolyMat K)ˣ :=
  ⟨letter x, letterInverse x, letter_mul_inverse x, inverse_mul_letter x⟩

def reducedLetterUnit (m : ℕ) (x : K) :
    (Mat ((Polynomial K) ⧸ truncationIdeal m))ˣ :=
  Units.map (Ideal.Quotient.mk (truncationIdeal m)).mapMatrix.toMonoidHom (letterUnit x)

@[simp] theorem reducedLetterUnit_val (m : ℕ) (x : K) :
    (reducedLetterUnit m x : Mat ((Polynomial K) ⧸ truncationIdeal m)) =
      reduceMatrix m (letter x) := rfl

@[simp] theorem reducedLetterUnit_inverse_val (m : ℕ) (x : K) :
    (((reducedLetterUnit m x)⁻¹ : (Mat ((Polynomial K) ⧸ truncationIdeal m))ˣ) :
      Mat ((Polynomial K) ⧸ truncationIdeal m)) =
      reduceMatrix m (letterInverse x) := rfl

theorem reduceMatrix_mul (m : ℕ) (M N : PolyMat K) :
    reduceMatrix m (M*N) = reduceMatrix m M * reduceMatrix m N :=
  (Ideal.Quotient.mk (truncationIdeal m)).mapMatrix.map_mul M N

theorem reduced_alternating_product (m : ℕ) (l : List (K × K)) :
    (groupAlternatingProduct
      (G := (Mat ((Polynomial K) ⧸ truncationIdeal m))ˣ)
      (l.map fun p => (reducedLetterUnit m p.1, reducedLetterUnit m p.2)) :
      Mat ((Polynomial K) ⧸ truncationIdeal m)) =
        reduceMatrix m (alternatingWord l) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, groupAlternatingProduct_cons, Units.val_mul,
      reducedLetterUnit_val, reducedLetterUnit_inverse_val,
      alternatingWord_cons, reduceMatrix_mul, ih]

/-- A closed bipartite walk with admissible labels is excluded in odd truncations. -/
theorem no_short_closed_group_walk_odd
    (p : K × K) (l : List (K × K)) (m : ℕ)
    (left : (Mat ((Polynomial K) ⧸ truncationIdeal m))ˣ)
    (steps : List ((Mat ((Polynomial K) ⧸ truncationIdeal m))ˣ ×
                  (Mat ((Polynomial K) ⧸ truncationIdeal m))ˣ))
    (hclose : lastLeftVertex left steps = left)
    (hedges : ((p :: l).map fun q =>
      (reducedLetterUnit m q.1, reducedLetterUnit m q.2)) =
        cycleEdgePairs left steps)
    (hadm : CyclicallyAdmissible p l)
    (hlen : (p :: l).length ≤ 2*m-1) (hm : 0 < m) : False := by
  have hc := closed_cycle_product left steps hclose
  rw [← hedges] at hc
  have hv := congrArg
    (fun u : (Mat ((Polynomial K) ⧸ truncationIdeal m))ˣ =>
      (u : Mat ((Polynomial K) ⧸ truncationIdeal m))) hc
  rw [reduced_alternating_product] at hv
  exact alternating_reduction_ne_one p l m hadm hlen hm hv

end

end Suspension.Trace
