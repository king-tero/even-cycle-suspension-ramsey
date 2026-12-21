import Suspension.Trace

set_option autoImplicit false

namespace Suspension.Trace

open Matrix Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The distinguished upper unipotent matrices add their parameters. -/
theorem upperCentralRepresentative_mul (m : ℕ) (c d : K) :
    upperCentralRepresentative m c * upperCentralRepresentative m d =
      upperCentralRepresentative m (c+d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upperCentralRepresentative, Matrix.mul_apply, Fin.sum_univ_two, C_add]
  ring

@[simp] theorem upperCentralRepresentative_zero (m : ℕ) :
    upperCentralRepresentative (K := K) m 0 = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperCentralRepresentative]

/-- A unit representative of the subgroup removed in the even branch. -/
def upperCentralPolyUnit (m : ℕ) (c : K) : (PolyMat K)ˣ :=
  ⟨upperCentralRepresentative m c, upperCentralRepresentative m (-c), by
    rw [upperCentralRepresentative_mul]
    simp, by
    rw [upperCentralRepresentative_mul]
    simp⟩

abbrev TruncatedUnit (K : Type*) [Field K] (m : ℕ) :=
  (Mat ((Polynomial K) ⧸ truncationIdeal (m+1)))ˣ

/-- The unit I+c X^m E12 modulo X^(m+1). -/
def upperCentralUnit (m : ℕ) (c : K) : TruncatedUnit K m :=
  Units.map (Ideal.Quotient.mk (truncationIdeal (m+1))).mapMatrix.toMonoidHom
    (upperCentralPolyUnit m c)

@[simp] theorem upperCentralUnit_val (m : ℕ) (c : K) :
    (upperCentralUnit m c : Mat ((Polynomial K) ⧸ truncationIdeal (m+1))) =
      reduceMatrix (m+1) (upperCentralRepresentative m c) := rfl

@[simp] theorem upperCentralUnit_zero (m : ℕ) : upperCentralUnit (K := K) m 0 = 1 := by
  apply Units.ext
  simp

@[simp] theorem upperCentralUnit_mul (m : ℕ) (c d : K) :
    upperCentralUnit m c * upperCentralUnit m d = upperCentralUnit m (c+d) := by
  apply Units.ext
  simp only [Units.val_mul, upperCentralUnit_val, ← reduceMatrix_mul,
    upperCentralRepresentative_mul]

@[simp] theorem upperCentralUnit_inv (m : ℕ) (c : K) :
    (upperCentralUnit m c)⁻¹ = upperCentralUnit m (-c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upperCentralUnit_mul]
  simp

/-- Every curve label commutes with the distinguished upper subgroup. -/
theorem reducedLetterUnit_commutes_upperCentral (m : ℕ) (x c : K) :
    upperCentralUnit m c * reducedLetterUnit (m+1) x =
      reducedLetterUnit (m+1) x * upperCentralUnit m c := by
  apply Units.ext
  simp only [Units.val_mul, upperCentralUnit_val, reducedLetterUnit_val,
    ← reduceMatrix_mul]
  apply (reduceMatrix_eq_iff (m+1) _ _).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · refine ⟨C (-c*x), ?_⟩
    simp [upperCentralRepresentative, letter, upper, lower, pow_succ]
    ring
  · refine ⟨C (c*x^2), ?_⟩
    simp [upperCentralRepresentative, letter, upper, lower, pow_succ]
    ring
  · refine ⟨0, ?_⟩
    simp [upperCentralRepresentative, letter, upper, lower]
  · refine ⟨C (c*x), ?_⟩
    simp [upperCentralRepresentative, letter, upper, lower, pow_succ]
    ring

/-- A concrete ambient subgroup containing the curve and its central quotient kernel. -/
def evenRelevantGroup (K : Type*) [Field K] (m : ℕ) : Subgroup (TruncatedUnit K m) :=
  Subgroup.centralizer (Set.range (upperCentralUnit (K := K) m))

theorem upperCentralUnit_mem_relevant (m : ℕ) (c : K) :
    upperCentralUnit m c ∈ evenRelevantGroup K m := by
  intro u hu
  rcases hu with ⟨d, rfl⟩
  simp only [upperCentralUnit_mul, add_comm]

theorem reducedLetterUnit_mem_relevant (m : ℕ) (x : K) :
    reducedLetterUnit (m+1) x ∈ evenRelevantGroup K m := by
  intro u hu
  rcases hu with ⟨c, rfl⟩
  exact reducedLetterUnit_commutes_upperCentral m x c

/-- The central subgroup, with no enlargement of its elements. -/
def evenCentralSubgroup (m : ℕ) : Subgroup (evenRelevantGroup K m) where
  carrier := {u | ∃ c : K, (u : TruncatedUnit K m) = upperCentralUnit m c}
  one_mem' := ⟨0, (upperCentralUnit_zero m).symm⟩
  mul_mem' := by
    rintro u v ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c+d, ?_⟩
    change (u : TruncatedUnit K m) * v = _
    rw [hc, hd, upperCentralUnit_mul]
  inv_mem' := by
    rintro u ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    change (u : TruncatedUnit K m)⁻¹ = _
    rw [hc, upperCentralUnit_inv]

instance evenCentralSubgroup_normal (m : ℕ) : (evenCentralSubgroup (K := K) m).Normal where
  conj_mem := by
    intro u hu g
    rcases hu with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change (g : TruncatedUnit K m) * u * (g : TruncatedUnit K m)⁻¹ = _
    rw [hc]
    have hcomm := g.property (upperCentralUnit m c) ⟨c, rfl⟩
    rw [← hcomm]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- The even matrix quotient; equality to one means precisely an upper central matrix. -/
abbrev EvenQuotient (K : Type*) [Field K] (m : ℕ) :=
  (evenRelevantGroup K m) ⧸ evenCentralSubgroup m

/-- The quotient kernel consists exactly of the displayed upper matrices. -/
theorem evenQuotient_eq_one_iff (m : ℕ) (u : evenRelevantGroup K m) :
    (QuotientGroup.mk u : EvenQuotient K m) = 1 ↔
      ∃ c : K, (u : TruncatedUnit K m) = upperCentralUnit m c :=
  QuotientGroup.eq_one_iff u

/-- Two representatives are equivalent precisely by a distinguished upper factor. -/
theorem evenQuotient_eq_iff (m : ℕ) (u v : evenRelevantGroup K m) :
    (QuotientGroup.mk u : EvenQuotient K m) = QuotientGroup.mk v ↔
      ∃ c : K, (u : TruncatedUnit K m) =
        (v : TruncatedUnit K m) * upperCentralUnit m c := by
  constructor
  · intro h
    rcases (QuotientGroup.eq_iff_div_mem.mp h : u/v ∈ evenCentralSubgroup m) with ⟨c, hc⟩
    change (u : TruncatedUnit K m) / (v : TruncatedUnit K m) = upperCentralUnit m c at hc
    refine ⟨c, ?_⟩
    have he := congrArg (fun z : TruncatedUnit K m => z * (v : TruncatedUnit K m)) hc
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one] at he
    rw [he]
    exact v.property (upperCentralUnit m c) ⟨c, rfl⟩
  · rintro ⟨c, hc⟩
    apply QuotientGroup.eq_iff_div_mem.mpr
    refine ⟨c, ?_⟩
    change (u : TruncatedUnit K m) / (v : TruncatedUnit K m) = upperCentralUnit m c
    rw [hc, ← v.property (upperCentralUnit m c) ⟨c, rfl⟩]
    simp only [div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]

/-- The curve label before taking the even central quotient. -/
def evenLiftLetter (m : ℕ) (x : K) : evenRelevantGroup K m :=
  ⟨reducedLetterUnit (m+1) x, reducedLetterUnit_mem_relevant m x⟩

/-- The curve label in the actual central quotient. -/
def evenLetter (m : ℕ) (x : K) : EvenQuotient K m :=
  QuotientGroup.mk (evenLiftLetter m x)

section GroupHom

variable {G H : Type*} [Group G] [Group H]

/-- Alternating products commute with every group homomorphism. -/
theorem map_groupAlternatingProduct (f : G →* H) (l : List (G × G)) :
    f (groupAlternatingProduct l) =
      groupAlternatingProduct (l.map fun p => (f p.1, f p.2)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [groupAlternatingProduct_cons, List.map_cons, map_mul, map_inv, ih]

/-- A nonidentity alternating label product excludes a closed product walk. -/
theorem no_closed_group_walk_of_product_ne_one
    {A : Type*} (label : A → G) (labels : List (A × A))
    (left : G) (steps : List (G × G))
    (hclose : lastLeftVertex left steps = left)
    (hedges : (labels.map fun p => (label p.1, label p.2)) = cycleEdgePairs left steps)
    (hne : groupAlternatingProduct (labels.map fun p => (label p.1, label p.2)) ≠ 1) :
    False := by
  apply hne
  rw [hedges]
  exact closed_cycle_product left steps hclose

end GroupHom

/-- Lifting the alternating product recovers the reduced polynomial matrix. -/
theorem even_lift_alternating_product (m : ℕ) (l : List (K × K)) :
    (((groupAlternatingProduct (l.map fun p => (evenLiftLetter m p.1,
      evenLiftLetter m p.2)) : evenRelevantGroup K m) : TruncatedUnit K m) :
      Mat ((Polynomial K) ⧸ truncationIdeal (m+1))) =
        reduceMatrix (m+1) (alternatingWord l) := by
  have h := map_groupAlternatingProduct (evenRelevantGroup K m).subtype
    (l.map fun p => (evenLiftLetter m p.1, evenLiftLetter m p.2))
  have hv := congrArg (fun u : TruncatedUnit K m =>
    (u : Mat ((Polynomial K) ⧸ truncationIdeal (m+1)))) h
  simpa only [List.map_map, Function.comp_def, evenLiftLetter,
    Subgroup.subtype_apply, reduced_alternating_product] using hv

/-- In the even quotient, the alternating product cannot be the identity. -/
theorem even_alternating_product_ne_one
    (p : K × K) (l : List (K × K)) (m : ℕ)
    (hadm : CyclicallyAdmissible p l) (hlen : (p :: l).length ≤ 2*m) :
    groupAlternatingProduct ((p :: l).map fun q =>
      (evenLetter m q.1, evenLetter m q.2)) ≠ 1 := by
  intro heq
  let u : evenRelevantGroup K m := groupAlternatingProduct
    ((p :: l).map fun q => (evenLiftLetter m q.1, evenLiftLetter m q.2))
  have hq : QuotientGroup.mk u = (1 : EvenQuotient K m) := by
    have h := map_groupAlternatingProduct (QuotientGroup.mk' (evenCentralSubgroup m))
      ((p :: l).map fun q => (evenLiftLetter m q.1, evenLiftLetter m q.2))
    simp only [List.map_map, Function.comp_def] at h
    exact h.trans heq
  have hmem : u ∈ evenCentralSubgroup m := (QuotientGroup.eq_one_iff u).mp hq
  rcases hmem with ⟨c, hc⟩
  have hv := congrArg (fun v : TruncatedUnit K m =>
    (v : Mat ((Polynomial K) ⧸ truncationIdeal (m+1)))) hc
  change (((groupAlternatingProduct ((p :: l).map fun q =>
      (evenLiftLetter m q.1, evenLiftLetter m q.2)) : evenRelevantGroup K m) : TruncatedUnit K m) :
      Mat ((Polynomial K) ⧸ truncationIdeal (m+1))) = _ at hv
  rw [even_lift_alternating_product, upperCentralUnit_val] at hv
  exact alternating_reduction_ne_upperCentral p l m c hadm hlen hv

/-- Distinct field labels stay distinct after taking the even central quotient. -/
theorem evenLetter_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (evenLetter (K := K) m) := by
  intro x y hxy
  by_contra hne
  have hadm : CyclicallyAdmissible (x,y) [] := by
    exact ⟨hne, Ne.symm hne, trivial⟩
  have hlen : ((x,y) :: ([] : List (K × K))).length ≤ 2*m := by
    simp only [List.length_cons, List.length_nil]
    omega
  apply even_alternating_product_ne_one (x,y) [] m hadm hlen
  simp [groupAlternatingProduct_cons, hxy]

/-- No admissible short closed product walk exists in the actual even quotient. -/
theorem no_short_closed_group_walk_even
    (p : K × K) (l : List (K × K)) (m : ℕ)
    (left : EvenQuotient K m) (steps : List (EvenQuotient K m × EvenQuotient K m))
    (hclose : lastLeftVertex left steps = left)
    (hedges : ((p :: l).map fun q => (evenLetter m q.1, evenLetter m q.2)) =
      cycleEdgePairs left steps)
    (hadm : CyclicallyAdmissible p l) (hlen : (p :: l).length ≤ 2*m) : False := by
  exact no_closed_group_walk_of_product_ne_one (evenLetter m) (p :: l) left steps
    hclose hedges (even_alternating_product_ne_one p l m hadm hlen)

end
end Suspension.Trace
