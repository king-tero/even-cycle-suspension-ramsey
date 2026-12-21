import Mathlib

/-! Signature refinement, residue correction, and ordinary forbidden-pattern transfer. -/

set_option autoImplicit false

namespace Suspension.Transfer

open scoped BigOperators

theorem coordinate_pair_separator {P C V : Type*} (u : P → C → V)
    (hu : Function.Injective u) (i k : P) (hik : i ≠ k) :
    ∃ a, u i a ≠ u k a := by
  classical
  by_contra h
  push Not at h
  apply hik
  apply hu
  funext a
  exact h a

noncomputable def signatureCount {P S : Type*} [Fintype P] (σ : P → S) : ℕ := by
  classical
  exact (Finset.univ.image σ).card

theorem signatureCount_le {P S : Type*} [Fintype P] (σ : P → S) :
    signatureCount σ ≤ Fintype.card P := by
  classical
  exact Finset.card_image_le.trans_eq (Finset.card_univ)

theorem injective_of_signatureCount {P S : Type*} [Fintype P] (σ : P → S)
    (h : Fintype.card P ≤ signatureCount σ) : Function.Injective σ := by
  classical
  have hc : (Finset.univ.image σ).card = (Finset.univ : Finset P).card := by
    exact le_antisymm Finset.card_image_le (by
      simpa only [signatureCount, Finset.card_univ] using h)
  have hi := Finset.card_image_iff.mp hc
  intro x y hxy
  exact hi (Finset.mem_univ x) (Finset.mem_univ y) hxy

theorem signatureCount_refine_strict {P S V : Type*} [Fintype P]
    (σ : P → S) (φ : P → V) {i k : P}
    (hσ : σ i = σ k) (hφ : φ i ≠ φ k) :
    signatureCount σ < signatureCount (fun v => (σ v, φ v)) := by
  classical
  let t := Finset.univ.image (fun v => (σ v, φ v))
  have himage : t.image Prod.fst = Finset.univ.image σ := by
    simp [t, Finset.image_image, Function.comp_def]
  have hle : (t.image Prod.fst).card ≤ t.card := Finset.card_image_le
  have hne : (t.image Prod.fst).card ≠ t.card := by
    intro he
    have hi := Finset.card_image_iff.mp he
    have hp : (σ i, φ i) = (σ k, φ k) :=
      hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩) hσ
    exact hφ (congrArg Prod.snd hp)
  have hlt := lt_of_le_of_ne hle hne
  have hold : signatureCount σ = (t.image Prod.fst).card := by
    rw [himage]
    rfl
  have hnew : signatureCount (fun v => (σ v, φ v)) = t.card := by
    unfold signatureCount
    congr 1
    ext x
    simp [t]
  rw [hold, hnew]
  exact hlt

section Block

variable {F K P U I : Type*} [Field F] [Field K] [Algebra F K]

theorem exists_normalized_delta (β : K →ₗ[F] F) (hne : β ≠ 0) :
    ∃ δ, β δ = 1 := by
  have hx : ∃ x, β x ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hx
  refine ⟨(β x)⁻¹ • x, ?_⟩
  simp [hx]

theorem residue_and_split (β : K →ₗ[F] F) (δ R z : K)
    (hδ : β δ = 1) (hz : z ≠ 0) :
    ∃ c : K, ∃ d : F, c * z - d • δ = R ∧ β (c * z) = 1 := by
  let d : F := 1 - β R
  let c : K := (R + d • δ) / z
  have hc : c * z = R + d • δ := by
    dsimp [c]
    exact div_mul_cancel₀ _ hz
  refine ⟨c, d, ?_, ?_⟩
  · rw [hc]
    abel
  · rw [hc, map_add, map_smul, hδ]
    simp [d]

structure BlockChoice (P K F I : Type*) where
  left : P
  right : P
  index : I
  multiplier : K
  digit : F

def blockComponent (β : K →ₗ[F] F) (h : I → U → K) (u : P → U)
    (c : BlockChoice P K F I) (v : P) : F :=
  β (c.multiplier * h c.index (u v))

def blockShift [DecidableEq P] (δ : K) (h : I → U → K) (u : P → U)
    (c : BlockChoice P K F I) (v : P) : K :=
  (if v = c.left then c.multiplier * h c.index (u v) - c.digit • δ else 0) +
  (if v = c.right then -(c.multiplier * h c.index (u v)) else 0)

def blockCorrection [DecidableEq P] (δ : K) (h : I → U → K)
    (c : BlockChoice P K F I) (v : P) (x : U) : K :=
  (if v = c.left then c.multiplier * h c.index x - c.digit • δ else 0) +
  (if v = c.right then -(c.multiplier * h c.index x) else 0)

theorem blockCorrection_at_vertex [DecidableEq P]
    (δ : K) (h : I → U → K) (u : P → U) (c : BlockChoice P K F I) (v : P) :
    blockCorrection δ h c v (u v) = blockShift δ h u c v := rfl

theorem blockShift_sum [Fintype P] [DecidableEq P]
    (δ : K) (h : I → U → K) (u : P → U) (c : BlockChoice P K F I) :
    (∑ v, blockShift δ h u c v) =
      c.multiplier * (h c.index (u c.left) - h c.index (u c.right)) -
        c.digit • δ := by
  simp only [blockShift, Finset.sum_add_distrib]
  simp
  ring

theorem exists_blockChoice [Fintype P] [DecidableEq P]
    (β : K →ₗ[F] F) (δ R : K) (hδ : β δ = 1)
    (h : I → U → K) (u : P → U)
    (sep : ∀ i k, i ≠ k → ∃ a, h a (u i) ≠ h a (u k))
    (i k : P) (hik : i ≠ k) :
    ∃ c : BlockChoice P K F I,
      c.left = i ∧ c.right = k ∧
      (∑ v, blockShift δ h u c v) = R ∧
      blockComponent β h u c i - blockComponent β h u c k = 1 := by
  obtain ⟨a, ha⟩ := sep i k hik
  obtain ⟨c, d, hres, hsplit⟩ := residue_and_split β δ R
    (h a (u i) - h a (u k)) hδ (sub_ne_zero.mpr ha)
  refine ⟨⟨i, k, a, c, d⟩, rfl, rfl, ?_, ?_⟩
  · simpa only [blockShift_sum] using hres
  · simpa only [blockComponent, ← map_sub, ← mul_sub] using hsplit

end Block

section Refinement

universe u v w

variable {P : Type w} {F : Type u} [Fintype P]

/-- Each unused coordinate can split any prescribed distinct pair. -/
theorem refine_signatures (n : ℕ) :
    ∀ (Step : Fin n → Type v) (component : ∀ j, Step j → P → F)
      (Valid : ∀ j, Step j → Prop)
      (_available : ∀ j, ∃ c, Valid j c)
      (_split : ∀ j i k, i ≠ k →
        ∃ c, Valid j c ∧ component j c i ≠ component j c k)
      (S : Type u) (σ : P → S),
      Fintype.card P ≤ signatureCount σ + n →
      ∃ c : ∀ j, Step j, (∀ j, Valid j (c j)) ∧
        Function.Injective (fun v => (σ v, fun j => component j (c j) v)) := by
  classical
  induction n with
  | zero =>
      intro Step component Valid available split S σ budget
      refine ⟨(fun j => Fin.elim0 j), ?_, ?_⟩
      · intro j
        exact Fin.elim0 j
      · have hi : Function.Injective σ := injective_of_signatureCount σ (by simpa using budget)
        intro x y hxy
        exact hi (congrArg Prod.fst hxy)
  | succ n ih =>
      intro Step component Valid available split S σ budget
      by_cases hi : Function.Injective σ
      · let c : ∀ j, Step j := fun j => Classical.choose (available j)
        refine ⟨c, fun j => Classical.choose_spec (available j), ?_⟩
        intro x y hxy
        exact hi (congrArg Prod.fst hxy)
      · obtain ⟨i, k, hikσ, hik⟩ := Function.not_injective_iff.mp hi
        obtain ⟨c₀, hc₀, hsplit⟩ := split 0 i k hik
        let σ' : P → S × F := fun x => (σ x, component 0 c₀ x)
        have hprogress : signatureCount σ < signatureCount σ' :=
          signatureCount_refine_strict σ (component 0 c₀) hikσ hsplit
        have nextBudget : Fintype.card P ≤ signatureCount σ' + n := by omega
        obtain ⟨tail, htail, hinj⟩ := ih
          (fun j => Step j.succ) (fun j => component j.succ)
          (fun j => Valid j.succ) (fun j => available j.succ)
          (fun j => split j.succ) (S × F) σ' nextBudget
        let c : ∀ j, Step j := Fin.cases c₀ tail
        refine ⟨c, ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · exact hc₀
          · exact htail j
        · intro x y hxy
          have hfirst : σ x = σ y := congrArg Prod.fst hxy
          have hzero : component 0 c₀ x = component 0 c₀ y := by
            simpa [c] using congrArg (fun z => z.2 (0 : Fin (n + 1))) hxy
          have hrest : (fun j => component j.succ (tail j) x) =
              (fun j => component j.succ (tail j) y) := by
            funext j
            simpa [c] using congrArg (fun z => z.2 j.succ) hxy
          exact hinj (Prod.ext (Prod.ext hfirst hzero) hrest)

theorem separate_with_card_sub_one [Nonempty P] [Zero F]
    (Step : Fin (Fintype.card P - 1) → Type v)
    (component : ∀ j, Step j → P → F) (Valid : ∀ j, Step j → Prop)
    (available : ∀ j, ∃ c, Valid j c)
    (split : ∀ j i k, i ≠ k →
      ∃ c, Valid j c ∧ component j c i ≠ component j c k) :
    ∃ c : ∀ j, Step j, (∀ j, Valid j (c j)) ∧
      Function.Injective (fun x j => component j (c j) x) := by
  classical
  have hcount : signatureCount (fun _ : P => (0 : F)) = 1 := by
    unfold signatureCount
    rw [Finset.image_const Finset.univ_nonempty]
    simp
  have hpos : 0 < Fintype.card P := Fintype.card_pos
  have budget : Fintype.card P ≤ signatureCount (fun _ : P => (0 : F)) +
      (Fintype.card P - 1) := by rw [hcount]; omega
  obtain ⟨c, hc, hi⟩ := refine_signatures (Fintype.card P - 1)
    Step component Valid available split F (fun _ => 0) budget
  refine ⟨c, hc, ?_⟩
  intro x y hxy
  exact hi (Prod.ext rfl hxy)

end Refinement

section Simultaneous

variable {P U F : Type*} [Fintype P] [DecidableEq P] [Nontrivial P] [Field F]

/-- The block fields and their residue targets may vary with the block. -/
theorem simultaneous_residues_and_signatures
    (K : Fin (Fintype.card P - 1) → Type*)
    (I : Fin (Fintype.card P - 1) → Type*)
    [∀ j, Field (K j)] [∀ j, Algebra F (K j)]
    (β : ∀ j, K j →ₗ[F] F) (δ R : ∀ j, K j)
    (hδ : ∀ j, β j (δ j) = 1)
    (h : ∀ j, I j → U → K j) (u : P → U)
    (sep : ∀ j i k, i ≠ k → ∃ a, h j a (u i) ≠ h j a (u k)) :
    ∃ c : ∀ j, BlockChoice P (K j) F (I j),
      (∀ j, (c j).left ≠ (c j).right ∧
        (∑ v, blockShift (δ j) (h j) u (c j) v) = R j) ∧
      Function.Injective (fun v j => blockComponent (β j) (h j) u (c j) v) := by
  classical
  let Step := fun j => BlockChoice P (K j) F (I j)
  let component := fun j (c : Step j) => blockComponent (β j) (h j) u c
  let Valid := fun j (c : Step j) => c.left ≠ c.right ∧
    (∑ v, blockShift (δ j) (h j) u c v) = R j
  have split : ∀ j i k, i ≠ k →
      ∃ c : Step j, Valid j c ∧ component j c i ≠ component j c k := by
    intro j i k hik
    obtain ⟨c, hleft, hright, hres, hsplit⟩ :=
      exists_blockChoice (β j) (δ j) (R j) (hδ j) (h j) u (sep j) i k hik
    refine ⟨c, ⟨?_, hres⟩, ?_⟩
    · simpa [hleft, hright] using hik
    · intro he
      change blockComponent (β j) (h j) u c i = blockComponent (β j) (h j) u c k at he
      rw [he, sub_self] at hsplit
      exact zero_ne_one hsplit
  have available : ∀ j, ∃ c : Step j, Valid j c := by
    obtain ⟨i, k, hik⟩ := exists_pair_ne P
    intro j
    obtain ⟨c, hc, _⟩ := split j i k hik
    exact ⟨c, hc⟩
  exact separate_with_card_sub_one Step component Valid available split

omit [DecidableEq P] [Nontrivial P] in
theorem corrected_block_sum {J A : Type*}
    [AddCommGroup A] (K : J → Type*) [∀ j, AddCommGroup (K j)]
    (χ : A ≃+ (∀ j, K j)) (α : P → A) (target : A)
    (shift : ∀ j, P → K j)
    (hshift : ∀ j, (∑ v, shift j v) = χ target j - ∑ v, χ (α v) j) :
    (∑ v, χ.symm (fun j => χ (α v) j + shift j v)) = target := by
  apply χ.injective
  simp only [map_sum, AddEquiv.apply_symm_apply]
  funext j
  simp only [Finset.sum_apply, Finset.sum_add_distrib]
  rw [hshift j]
  abel

end Simultaneous

section AssembledBlocks

variable {P U F A J : Type*} [DecidableEq P] [Field F] [AddCommGroup A]
    {K : J → Type*} {I : J → Type*}
    [∀ j, Field (K j)] [∀ j, Algebra F (K j)]

def signatureOfChoices (β : ∀ j, K j →ₗ[F] F) (h : ∀ j, I j → U → K j)
    (c : ∀ j, BlockChoice P (K j) F (I j)) (x : U) (j : J) : F :=
  β j ((c j).multiplier * h j (c j).index x)

def correctionOfChoices (χ : A ≃+ (∀ j, K j)) (δ : ∀ j, K j)
    (h : ∀ j, I j → U → K j) (c : ∀ j, BlockChoice P (K j) F (I j))
    (v : P) (x : U) : A :=
  χ.symm (fun j => blockCorrection (δ j) (h j) (c j) v x)

theorem assembled_correction_sum [Fintype P]
    (χ : A ≃+ (∀ j, K j)) (δ : ∀ j, K j)
    (h : ∀ j, I j → U → K j) (c : ∀ j, BlockChoice P (K j) F (I j))
    (u : P → U) (α : P → A) (target : A)
    (hc : ∀ j, (∑ v, blockShift (δ j) (h j) u (c j) v) =
      χ target j - ∑ v, χ (α v) j) :
    (∑ v, (α v + correctionOfChoices χ δ h c v (u v))) = target := by
  have he := corrected_block_sum K χ α target
    (fun j v => blockCorrection (δ j) (h j) (c j) v (u v))
    (by simpa only [blockCorrection_at_vertex] using hc)
  have hp : ∀ v, χ.symm (fun j => χ (α v) j +
      blockCorrection (δ j) (h j) (c j) v (u v)) =
      α v + correctionOfChoices χ δ h c v (u v) := by
    intro v
    apply χ.injective
    funext j
    simp [correctionOfChoices]
  simpa only [hp] using he

end AssembledBlocks

/-- Every ordered tuple obtains distinct roles while its full label sum is corrected. -/
theorem tuple_signature_and_sum
    {P U F A : Type*} [Fintype P] [DecidableEq P] [Nontrivial P]
    [Field F] [AddCommGroup A]
    (K : Fin (Fintype.card P - 1) → Type*)
    (I : Fin (Fintype.card P - 1) → Type*)
    [∀ j, Field (K j)] [∀ j, Algebra F (K j)]
    (χ : A ≃+ (∀ j, K j)) (β : ∀ j, K j →ₗ[F] F) (δ : ∀ j, K j)
    (hδ : ∀ j, β j (δ j) = 1) (h : ∀ j, I j → U → K j)
    (u : P → U) (α : P → A) (target : A)
    (sep : ∀ j i k, i ≠ k → ∃ a, h j a (u i) ≠ h j a (u k)) :
    ∃ c : ∀ j, BlockChoice P (K j) F (I j),
      Function.Injective (fun v => signatureOfChoices β h c (u v)) ∧
      (∑ v, (α v + correctionOfChoices χ δ h c v (u v))) = target := by
  obtain ⟨c, hc, hi⟩ := simultaneous_residues_and_signatures K I β δ
    (fun j => χ target j - ∑ v, χ (α v) j) hδ h u sep
  refine ⟨c, hi, ?_⟩
  exact assembled_correction_sum χ δ h c u α target (fun j => (hc j).2)

section ColorEmbedding

variable {P U A : Type*} [AddCommGroup A]

def translateVertex (shift : P → U → A) (v : P × (U × A)) : P × (U × A) :=
  (v.1, (v.2.1, v.2.2 + shift v.1 v.2.1))

theorem translateVertex_injective (shift : P → U → A) :
    Function.Injective (translateVertex shift) := by
  intro x y h
  rcases x with ⟨i, u, a⟩
  rcases y with ⟨j, v, b⟩
  have hi : i = j := congrArg Prod.fst h
  cases hi
  have hu : u = v := congrArg (fun z => z.2.1) h
  cases hu
  have ha : a + shift i u = b + shift i u := congrArg (fun z => z.2.2) h
  have hab : a = b := add_right_cancel ha
  cases hab
  rfl

variable [Fintype P]

def PartiteRelation (admissible : (P → U) → Prop) (target : (P → U) → A)
    (e : P → P × (U × A)) : Prop :=
  ∃ π : P ≃ P, (∀ i, (e (π i)).1 = i) ∧
    admissible (fun i => (e (π i)).2.1) ∧
    (∑ i, (e (π i)).2.2) = target (fun i => (e (π i)).2.1)

end ColorEmbedding

section ForbiddenPatterns

variable {P W V Z : Type*}

def PatternFree (pattern : (P → W) → Prop) (relation : (P → V) → Prop) : Prop :=
  ¬ ∃ f : W → V, Function.Injective f ∧
      ∀ e, pattern e → relation (fun i => f (e i))

theorem patternFree_pullback (pattern : (P → W) → Prop)
    (source : (P → V) → Prop) (target : (P → Z) → Prop)
    (f : V → Z) (hf : Function.Injective f)
    (preserves : ∀ e, source e → target (fun i => f (e i)))
    (hfree : PatternFree pattern target) : PatternFree pattern source := by
  intro h
  obtain ⟨g, hg, he⟩ := h
  apply hfree
  refine ⟨f ∘ g, hf.comp hg, ?_⟩
  intro e hee
  exact preserves (fun i => g (e i)) (he e hee)

end ForbiddenPatterns

section TotalColorEmbedding

variable {P U A S : Type*} [AddCommGroup A]

noncomputable def totalRole (σ : U → S) (assigned : P → S) (fallback : P) (u : U) : P := by
  classical
  exact if h : ∃ i, σ u = assigned i then Classical.choose h else fallback

theorem totalRole_eq (σ : U → S) (assigned : P → S) (fallback : P)
    (hinj : Function.Injective assigned) (u : U) (i : P) (h : σ u = assigned i) :
    totalRole σ assigned fallback u = i := by
  classical
  unfold totalRole
  rw [dite_eq_left ⟨i, h⟩]
  apply hinj
  exact (Classical.choose_spec (show ∃ j, σ u = assigned j from ⟨i, h⟩)).symm.trans h

noncomputable def totalColorEmbedding (σ : U → S) (assigned : P → S) (fallback : P)
    (shift : P → U → A) (v : U × A) : P × (U × A) :=
  translateVertex shift (totalRole σ assigned fallback v.1, v)

theorem totalColorEmbedding_injective (σ : U → S) (assigned : P → S) (fallback : P)
    (shift : P → U → A) : Function.Injective (totalColorEmbedding σ assigned fallback shift) := by
  intro v w h
  exact congrArg Prod.snd (translateVertex_injective shift h)

theorem totalColorEmbedding_of_position (σ : U → S) (assigned : P → S) (fallback : P)
    (hinj : Function.Injective assigned) (shift : P → U → A)
    (v : U × A) (i : P) (h : σ v.1 = assigned i) :
    totalColorEmbedding σ assigned fallback shift v = (i, (v.1, v.2 + shift i v.1)) := by
  unfold totalColorEmbedding
  rw [totalRole_eq σ assigned fallback hinj v.1 i h]
  rfl

variable [Fintype P]

def RawCoveredRelation (σ : U → S) (assigned : P → S) (shift : P → U → A)
    (admissible : (P → U) → Prop) (target : (P → U) → A) (e : P → U × A) : Prop :=
  ∃ π : P ≃ P, (∀ i, σ (e (π i)).1 = assigned i) ∧
    admissible (fun i => (e (π i)).1) ∧
    (∑ i, ((e (π i)).2 + shift i (e (π i)).1)) = target (fun i => (e (π i)).1)

theorem totalColorEmbedding_preserves_relation
    (σ : U → S) (assigned : P → S) (fallback : P)
    (hinj : Function.Injective assigned) (shift : P → U → A)
    (admissible : (P → U) → Prop) (target : (P → U) → A)
    (e : P → U × A) (he : RawCoveredRelation σ assigned shift admissible target e) :
    PartiteRelation admissible target
      (fun i => totalColorEmbedding σ assigned fallback shift (e i)) := by
  obtain ⟨π, hroles, hadm, hsum⟩ := he
  have hm : ∀ i, totalColorEmbedding σ assigned fallback shift (e (π i)) =
      (i, ((e (π i)).1, (e (π i)).2 + shift i (e (π i)).1)) :=
    fun i => totalColorEmbedding_of_position σ assigned fallback hinj shift
      (e (π i)) i (hroles i)
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i
    change (totalColorEmbedding σ assigned fallback shift (e (π i))).1 = i
    rw [hm i]
  · simpa only [hm] using hadm
  · simpa only [hm] using hsum

theorem raw_covered_relation_patternFree {W : Type*}
    (pattern : (P → W) → Prop) (σ : U → S) (assigned : P → S) (fallback : P)
    (hinj : Function.Injective assigned) (shift : P → U → A)
    (admissible : (P → U) → Prop) (target : (P → U) → A)
    (hfree : PatternFree pattern (PartiteRelation admissible target)) :
    PatternFree pattern (RawCoveredRelation σ assigned shift admissible target) := by
  exact patternFree_pullback pattern _ _ (totalColorEmbedding σ assigned fallback shift)
    (totalColorEmbedding_injective σ assigned fallback shift)
    (totalColorEmbedding_preserves_relation σ assigned fallback hinj shift admissible target) hfree

end TotalColorEmbedding

/-- The color covers the tuple in its assigned order; all other orders are also allowed. -/
theorem tuple_has_covered_color
    {P U F A : Type*} [Fintype P] [DecidableEq P] [Nontrivial P]
    [Field F] [AddCommGroup A]
    (K : Fin (Fintype.card P - 1) → Type*)
    (I : Fin (Fintype.card P - 1) → Type*)
    [∀ j, Field (K j)] [∀ j, Algebra F (K j)]
    (χ : A ≃+ (∀ j, K j)) (β : ∀ j, K j →ₗ[F] F) (δ : ∀ j, K j)
    (hδ : ∀ j, β j (δ j) = 1) (h : ∀ j, I j → U → K j)
    (admissible : (P → U) → Prop) (target : (P → U) → A)
    (u : P → U) (α : P → A) (hadm : admissible u)
    (sep : ∀ j i k, i ≠ k → ∃ a, h j a (u i) ≠ h j a (u k)) :
    ∃ c : ∀ j, BlockChoice P (K j) F (I j),
      Function.Injective (fun v => signatureOfChoices β h c (u v)) ∧
      RawCoveredRelation (signatureOfChoices β h c)
        (fun v => signatureOfChoices β h c (u v)) (correctionOfChoices χ δ h c)
        admissible target (fun v => (u v, α v)) := by
  obtain ⟨c, hi, hs⟩ := tuple_signature_and_sum K I χ β δ hδ h u α (target u) sep
  refine ⟨c, hi, Equiv.refl P, ?_, hadm, hs⟩
  intro i
  rfl

/-- A covering color has no ordinary injective copy of the forbidden pattern. -/
theorem tuple_has_safe_color
    {P U F A W : Type*} [Fintype P] [DecidableEq P] [Nontrivial P]
    [Field F] [AddCommGroup A]
    (K : Fin (Fintype.card P - 1) → Type*)
    (I : Fin (Fintype.card P - 1) → Type*)
    [∀ j, Field (K j)] [∀ j, Algebra F (K j)]
    (χ : A ≃+ (∀ j, K j)) (β : ∀ j, K j →ₗ[F] F) (δ : ∀ j, K j)
    (hδ : ∀ j, β j (δ j) = 1) (h : ∀ j, I j → U → K j)
    (pattern : (P → W) → Prop)
    (admissible : (P → U) → Prop) (target : (P → U) → A)
    (hfree : PatternFree pattern (PartiteRelation admissible target))
    (u : P → U) (α : P → A) (hadm : admissible u)
    (sep : ∀ j i k, i ≠ k → ∃ a, h j a (u i) ≠ h j a (u k)) :
    ∃ c : ∀ j, BlockChoice P (K j) F (I j),
      Function.Injective (fun v => signatureOfChoices β h c (u v)) ∧
      RawCoveredRelation (signatureOfChoices β h c)
        (fun v => signatureOfChoices β h c (u v)) (correctionOfChoices χ δ h c)
        admissible target (fun v => (u v, α v)) ∧
      PatternFree pattern (RawCoveredRelation (signatureOfChoices β h c)
        (fun v => signatureOfChoices β h c (u v)) (correctionOfChoices χ δ h c)
        admissible target) := by
  classical
  obtain ⟨c, hi, he⟩ := tuple_has_covered_color K I χ β δ hδ h
    admissible target u α hadm sep
  refine ⟨c, hi, he, ?_⟩
  exact raw_covered_relation_patternFree pattern _ _ (Classical.choice inferInstance)
    hi _ admissible target hfree

section ColorCounting

variable (P K F I : Type*)

def blockChoiceEquiv : BlockChoice P K F I ≃ P × P × I × K × F where
  toFun c := (c.left, c.right, c.index, c.multiplier, c.digit)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv x := by rcases x with ⟨i, k, a, c, d⟩; rfl

noncomputable instance blockChoiceFintype [Fintype P] [Fintype K] [Fintype F] [Fintype I] :
    Fintype (BlockChoice P K F I) :=
  Fintype.ofEquiv (P × P × I × K × F) (blockChoiceEquiv P K F I).symm

theorem blockChoice_card [Fintype P] [Fintype K] [Fintype F] [Fintype I] :
    Fintype.card (BlockChoice P K F I) =
      Fintype.card P * Fintype.card P * Fintype.card I * Fintype.card K * Fintype.card F := by
  rw [Fintype.card_congr (blockChoiceEquiv P K F I)]
  simp only [Fintype.card_prod]
  ring

/-- The growing factor is exactly the product of the block-field sizes. -/
theorem raw_color_card {J : Type*} [Fintype J] [DecidableEq J]
    [Fintype P] [DecidableEq P] [Fintype F]
    (K : J → Type*) (I : J → Type*) [∀ j, Fintype (K j)] [∀ j, Fintype (I j)] :
    Fintype.card ((∀ j, BlockChoice P (K j) F (I j)) × (P → J → F)) =
      (∏ j, Fintype.card (K j)) *
      ((∏ j, Fintype.card P * Fintype.card P * Fintype.card (I j) * Fintype.card F) *
        (Fintype.card F ^ Fintype.card J) ^ Fintype.card P) := by
  have hp : (∏ j, Fintype.card (BlockChoice P (K j) F (I j))) =
      (∏ j, Fintype.card (K j)) *
        (∏ j, Fintype.card P * Fintype.card P * Fintype.card (I j) * Fintype.card F) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [blockChoice_card]
    ring
  rw [Fintype.card_prod, Fintype.card_pi, hp]
  simp only [Fintype.card_fun]
  ring

theorem indexed_raw_color_card {J N : Type*} [Fintype J] [DecidableEq J]
    [Fintype N] [Fintype P] [DecidableEq P] [Fintype F]
    (K : J → Type*) (I : J → Type*) [∀ j, Fintype (K j)] [∀ j, Fintype (I j)] :
    Fintype.card (N × ((∀ j, BlockChoice P (K j) F (I j)) × (P → J → F))) =
      Fintype.card N * (∏ j, Fintype.card (K j)) *
      ((∏ j, Fintype.card P * Fintype.card P * Fintype.card (I j) * Fintype.card F) *
        (Fintype.card F ^ Fintype.card J) ^ Fintype.card P) := by
  rw [Fintype.card_prod, raw_color_card]
  ring

theorem multiplier_card {J : Type*} [Fintype J] [DecidableEq J] (K : J → Type*)
    [∀ j, Fintype (K j)] (p : ℕ) (dimensions : J → ℕ)
    (sizes : ∀ j, Fintype.card (K j) = p ^ dimensions j) :
    Fintype.card (∀ j, K j) = p ^ (∑ j, dimensions j) := by
  rw [Fintype.card_pi]
  simp_rw [sizes]
  exact Finset.prod_pow_eq_pow_sum Finset.univ dimensions p

theorem multiplier_card_label_dimension {J : Type*} [Fintype J] [DecidableEq J]
    (K : J → Type*) [∀ j, Fintype (K j)] (p e b : ℕ) (dimensions : J → ℕ)
    (sizes : ∀ j, Fintype.card (K j) = p ^ dimensions j)
    (total : (∑ j, dimensions j) = e * b) :
    Fintype.card (∀ j, K j) = (p ^ e) ^ b := by
  rw [multiplier_card K p dimensions sizes, total, pow_mul]

end ColorCounting

end Suspension.Transfer
