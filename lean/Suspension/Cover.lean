import Suspension.Transfer

set_option autoImplicit false

namespace Suspension.Transfer

open scoped BigOperators

def OrderedPair (P : Type*) := {x : P × P // x.1 ≠ x.2}

abbrev StrictChoice (P K F I : Type*) := OrderedPair P × I × K × F

def strictToBlock {P K F I : Type*} (c : StrictChoice P K F I) : BlockChoice P K F I :=
  ⟨c.1.val.1, c.1.val.2, c.2.1, c.2.2.1, c.2.2.2⟩

def strictOfBlock {P K F I : Type*} (c : BlockChoice P K F I)
    (h : c.left ≠ c.right) : StrictChoice P K F I :=
  (⟨(c.left, c.right), h⟩, c.index, c.multiplier, c.digit)

theorem strictToBlock_ofBlock {P K F I : Type*} (c : BlockChoice P K F I)
    (h : c.left ≠ c.right) : strictToBlock (strictOfBlock c h) = c := by
  cases c
  rfl

noncomputable instance orderedPairFintype (P : Type*) [Fintype P] : Fintype (OrderedPair P) := by
  classical
  unfold OrderedPair
  infer_instance

theorem orderedPair_card (P : Type*) [Fintype P] :
    Fintype.card (OrderedPair P) = Fintype.card P * (Fintype.card P - 1) := by
  classical
  let e : OrderedPair P ≃ ↥((Finset.univ : Finset P).offDiag) :=
    { toFun := fun x => ⟨x.val, Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, x.property⟩⟩
      invFun := fun x => ⟨x.val, (Finset.mem_offDiag.mp x.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]

abbrev CoverColor (P D N F : Type*) {J : Type*} (K I : J → Type*) :=
  D × N × ((∀ j, StrictChoice P (K j) F (I j)) × (P ↪ (J → F)))

theorem coverColor_card {P D N F J : Type*}
    [Fintype P] [DecidableEq P] [Fintype D] [Fintype N]
    [Fintype F] [Fintype J] [DecidableEq J]
    (K I : J → Type*) [∀ j, Fintype (K j)] [∀ j, Fintype (I j)] :
    Fintype.card (CoverColor P D N F K I) =
      Fintype.card D * Fintype.card N *
      (Fintype.card F ^ Fintype.card J).descFactorial (Fintype.card P) *
      ∏ j, (Fintype.card P * (Fintype.card P - 1) * Fintype.card (I j) *
        Fintype.card F * Fintype.card (K j)) := by
  have hs : ∀ j, Fintype.card (StrictChoice P (K j) F (I j)) =
      Fintype.card P * (Fintype.card P - 1) * Fintype.card (I j) *
        Fintype.card F * Fintype.card (K j) := by
    intro j
    simp only [StrictChoice, Fintype.card_prod, orderedPair_card]
    ring
  have hc : Fintype.card (∀ j, StrictChoice P (K j) F (I j)) =
      ∏ j, Fintype.card P * (Fintype.card P - 1) * Fintype.card (I j) *
        Fintype.card F * Fintype.card (K j) := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro j _
    exact hs j
  have ha : Fintype.card (P ↪ (J → F)) =
      (Fintype.card F ^ Fintype.card J).descFactorial (Fintype.card P) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fun]
  simp only [CoverColor, Fintype.card_prod, hc, ha]
  ring

section Unordered

variable {P V : Type*} [Fintype P] [DecidableEq V]

def UniformEdge (P V : Type*) [Fintype P] :=
  {s : Finset V // s.card = Fintype.card P}

def edgeOfEmbedding (e : P ↪ V) : UniformEdge P V :=
  ⟨Finset.univ.image e, by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ]⟩

noncomputable def edgeEquiv (e : UniformEdge P V) : P ≃ ↥e.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, e.property])

noncomputable def enumerateEdge (e : UniformEdge P V) : P ↪ V :=
  (edgeEquiv e).toEmbedding.trans (Function.Embedding.subtype _)

omit [DecidableEq V] in
theorem enumerateEdge_mem (e : UniformEdge P V) (i : P) : enumerateEdge e i ∈ e.val :=
  (edgeEquiv e i).property

omit [DecidableEq V] in
theorem enumerateEdge_surjective (e : UniformEdge P V) {v : V} (hv : v ∈ e.val) :
    ∃ i, enumerateEdge e i = v := by
  obtain ⟨i, hi⟩ := (edgeEquiv e).surjective ⟨v, hv⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem edgeOfEmbedding_enumerate (e : UniformEdge P V) : edgeOfEmbedding (enumerateEdge e) = e := by
  apply Subtype.ext
  ext v
  simp only [edgeOfEmbedding, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ enumerateEdge_mem e i,
    fun hv => enumerateEdge_surjective e hv⟩

theorem embedding_reorder (e f : P ↪ V) (h : edgeOfEmbedding e = edgeOfEmbedding f) :
    ∃ π : P ≃ P, ∀ i, e (π i) = f i := by
  classical
  have hs : ∀ i, ∃ j, e j = f i := by
    intro i
    have hm : f i ∈ (edgeOfEmbedding e).val := by
      rw [h]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact (Finset.mem_image.mp hm).imp (fun _ h => h.2)
  let g : P → P := fun i => Classical.choose (hs i)
  have hg : ∀ i, e (g i) = f i := fun i => Classical.choose_spec (hs i)
  have hgi : Function.Injective g := by
    intro i j hij
    apply f.injective
    rw [← hg i, ← hg j, hij]
  let π : P ≃ P := Equiv.ofBijective g ⟨hgi, Finite.surjective_of_injective hgi⟩
  exact ⟨π, hg⟩

def NoMonochromatic {W C : Type*} (pattern : (P → W) → Prop)
    (hp : ∀ e, pattern e → Function.Injective e) (coloring : UniformEdge P V → C) : Prop :=
  ¬ ∃ f : W ↪ V, ∃ c : C, ∀ e (he : pattern e),
      coloring (edgeOfEmbedding ((⟨e, hp e he⟩ : P ↪ W).trans f)) = c

theorem ordinary_coloring_of_cover {W C : Type*}
    (pattern : (P → W) → Prop) (hp : ∀ e, pattern e → Function.Injective e)
    (relation : C → (P → V) → Prop)
    (reorder : ∀ c e (π : P ≃ P), relation c e → relation c (fun i => e (π i)))
    (cover : ∀ e : P ↪ V, ∃ c, relation c e)
    (free : ∀ c, PatternFree pattern (relation c)) :
    ∃ coloring : UniformEdge P V → C, NoMonochromatic pattern hp coloring := by
  classical
  let coloring : UniformEdge P V → C :=
    fun s => Classical.choose (cover (enumerateEdge s))
  refine ⟨coloring, ?_⟩
  intro hmono
  obtain ⟨f, c, hmono⟩ := hmono
  apply free c
  refine ⟨f, f.injective, ?_⟩
  intro e he
  let emb : P ↪ V := (⟨e, hp e he⟩ : P ↪ W).trans f
  let s := edgeOfEmbedding emb
  have hcol : coloring s = c := hmono e he
  have hcovered : relation c (enumerateEdge s) := by
    have h := Classical.choose_spec (cover (enumerateEdge s))
    simpa only [← hcol] using h
  obtain ⟨π, hπ⟩ := embedding_reorder (enumerateEdge s) emb (edgeOfEmbedding_enumerate s)
  have hr := reorder c (enumerateEdge s) π hcovered
  convert hr using 1
  funext i
  exact (hπ i).symm

end Unordered

theorem rawCoveredRelation_reorder {P U A S : Type*} [Fintype P] [AddCommGroup A]
    (σ : U → S) (assigned : P → S) (shift : P → U → A)
    (admissible : (P → U) → Prop) (target : (P → U) → A)
    (e : P → U × A) (η : P ≃ P)
    (he : RawCoveredRelation σ assigned shift admissible target e) :
    RawCoveredRelation σ assigned shift admissible target (fun i => e (η i)) := by
  obtain ⟨π, hrole, hadm, hsum⟩ := he
  refine ⟨π.trans η.symm, ?_, ?_, ?_⟩
  · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using hrole
  · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using hadm
  · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using hsum

/-- Charts and local separators give an ordinary coloring of every uniform subset. -/
theorem transfer_ordinary_coloring
    {P V U A F D N W : Type*}
    [Fintype P] [DecidableEq P] [Nontrivial P] [DecidableEq V]
    [Field F] [Fintype F] [AddCommGroup A] [Fintype D] [Fintype N]
    (K I : Fin (Fintype.card P - 1) → Type*)
    [∀ j, Field (K j)] [∀ j, Algebra F (K j)]
    [∀ j, Fintype (K j)] [∀ j, Fintype (I j)]
    (charts : D → (V ≃ U × A))
    (chart_separates : ∀ e : P ↪ V, ∃ d,
      Function.Injective (fun i => (charts d (e i)).1))
    (χ : A ≃+ (∀ j, K j)) (β : ∀ j, K j →ₗ[F] F) (δ : ∀ j, K j)
    (normalized : ∀ j, β j (δ j) = 1)
    (h : ∀ j, I j → U → K j)
    (separates : ∀ j x y, x ≠ y → ∃ a, h j a x ≠ h j a y)
    (admissible : N → (P → U) → Prop) (target : N → (P → U) → A)
    (admissible_cover : ∀ u : P → U, ∃ ν, admissible ν u)
    (pattern : (P → W) → Prop) (pattern_injective : ∀ e, pattern e → Function.Injective e)
    (target_free : ∀ ν, PatternFree pattern (PartiteRelation (admissible ν) (target ν))) :
    ∃ coloring : UniformEdge P V → CoverColor P D N F K I,
      NoMonochromatic pattern pattern_injective coloring ∧
      Fintype.card (CoverColor P D N F K I) =
        Fintype.card D * Fintype.card N *
        (Fintype.card F ^ (Fintype.card P - 1)).descFactorial (Fintype.card P) *
        ∏ j, (Fintype.card P * (Fintype.card P - 1) * Fintype.card (I j) *
          Fintype.card F * Fintype.card (K j)) := by
  classical
  let blocks := fun c : CoverColor P D N F K I => fun j => strictToBlock (c.2.2.1 j)
  let sig := fun c : CoverColor P D N F K I => signatureOfChoices β h (blocks c)
  let shift := fun c : CoverColor P D N F K I => correctionOfChoices χ δ h (blocks c)
  let relation := fun (c : CoverColor P D N F K I) (e : P → V) =>
    RawCoveredRelation (sig c) c.2.2.2 (shift c) (admissible c.2.1) (target c.2.1)
      (fun i => charts c.1 (e i))
  have reordered : ∀ c e (π : P ≃ P), relation c e → relation c (fun i => e (π i)) := by
    intro c e π he
    exact rawCoveredRelation_reorder (sig c) c.2.2.2 (shift c)
      (admissible c.2.1) (target c.2.1) (fun i => charts c.1 (e i)) π he
  have free : ∀ c, PatternFree pattern (relation c) := by
    intro c
    have hraw := raw_covered_relation_patternFree pattern (sig c) c.2.2.2
      (Classical.choice inferInstance) c.2.2.2.injective (shift c)
      (admissible c.2.1) (target c.2.1) (target_free c.2.1)
    exact patternFree_pullback pattern (relation c) _ (charts c.1) (charts c.1).injective
      (fun _ he => he) hraw
  have cover : ∀ e : P ↪ V, ∃ c, relation c e := by
    intro e
    obtain ⟨d, hd⟩ := chart_separates e
    let u : P → U := fun i => (charts d (e i)).1
    let α : P → A := fun i => (charts d (e i)).2
    obtain ⟨ν, hν⟩ := admissible_cover u
    have sep : ∀ j i k, i ≠ k → ∃ a, h j a (u i) ≠ h j a (u k) := by
      intro j i k hik
      exact separates j (u i) (u k) (fun he => hik (hd he))
    obtain ⟨c, hc, hi⟩ := simultaneous_residues_and_signatures K I β δ
      (fun j => χ (target ν u) j - ∑ v, χ (α v) j) normalized h u sep
    let sc := fun j => strictOfBlock (c j) (hc j).1
    let assigned : P ↪ (Fin (Fintype.card P - 1) → F) :=
      ⟨fun v => signatureOfChoices β h c (u v), hi⟩
    let color : CoverColor P D N F K I := (d, ν, sc, assigned)
    have hsum : (∑ v, (α v + correctionOfChoices χ δ h c v (u v))) = target ν u :=
      assembled_correction_sum χ δ h c u α (target ν u) (fun j => (hc j).2)
    have hr : RawCoveredRelation (signatureOfChoices β h c)
        (fun v => signatureOfChoices β h c (u v)) (correctionOfChoices χ δ h c)
        (admissible ν) (target ν) (fun v => (u v, α v)) := by
      refine ⟨Equiv.refl P, ?_, hν, hsum⟩
      intro i
      rfl
    refine ⟨color, ?_⟩
    change RawCoveredRelation (signatureOfChoices β h (fun j => strictToBlock (sc j)))
      assigned (correctionOfChoices χ δ h (fun j => strictToBlock (sc j)))
      (admissible ν) (target ν) (fun i => charts d (e i))
    have hb : (fun j => strictToBlock (sc j)) = c := by
      funext j
      exact strictToBlock_ofBlock (c j) (hc j).1
    rw [hb]
    change RawCoveredRelation (signatureOfChoices β h c)
      (fun v => signatureOfChoices β h c (u v)) (correctionOfChoices χ δ h c)
      (admissible ν) (target ν) (fun i => charts d (e i))
    have ht : (fun v => (u v, α v)) = (fun i => charts d (e i)) := by
      funext i
      exact Prod.eta _
    rw [← ht]
    exact hr
  obtain ⟨coloring, hcoloring⟩ :=
    ordinary_coloring_of_cover pattern pattern_injective relation reordered cover free
  refine ⟨coloring, hcoloring, ?_⟩
  simpa only [Fintype.card_fin] using coverColor_card (P := P) (D := D) (N := N) (F := F) K I

theorem coverColor_card_le {P D N F J : Type*}
    [Fintype P] [DecidableEq P] [Fintype D] [Fintype N]
    [Fintype F] [Fintype J] [DecidableEq J]
    (K I : J → Type*) [∀ j, Fintype (K j)] [∀ j, Fintype (I j)]
    (H : ℕ) (indices : ∀ j, Fintype.card (I j) ≤ H) :
    Fintype.card (CoverColor P D N F K I) ≤
      Fintype.card D * Fintype.card N *
      (Fintype.card F ^ Fintype.card J).descFactorial (Fintype.card P) *
      ((Fintype.card F * Fintype.card P * (Fintype.card P - 1) * H) ^ Fintype.card J *
        ∏ j, Fintype.card (K j)) := by
  have hp : (∏ j, Fintype.card P * (Fintype.card P - 1) * Fintype.card (I j) *
      Fintype.card F * Fintype.card (K j)) ≤
      ∏ j, (Fintype.card F * Fintype.card P * (Fintype.card P - 1) * H) *
        Fintype.card (K j) := by
    apply Finset.prod_le_prod
    intro j _
    calc
      _ = (Fintype.card F * Fintype.card P * (Fintype.card P - 1) *
          Fintype.card (K j)) * Fintype.card (I j) := by ring
      _ ≤ (Fintype.card F * Fintype.card P * (Fintype.card P - 1) *
          Fintype.card (K j)) * H := Nat.mul_le_mul_left _ (indices j)
      _ = _ := by ring
  rw [coverColor_card]
  calc
    _ ≤ _ * (∏ j, (Fintype.card F * Fintype.card P * (Fintype.card P - 1) * H) *
        Fintype.card (K j)) := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem coverColor_card_bound_dimensions {P D N F J : Type*}
    [Fintype P] [DecidableEq P] [Fintype D] [Fintype N]
    [Fintype F] [Fintype J] [DecidableEq J]
    (K I : J → Type*) [∀ j, Fintype (K j)] [∀ j, Fintype (I j)]
    (p e b H : ℕ) (dimensions : J → ℕ)
    (base_size : Fintype.card F = p)
    (sizes : ∀ j, Fintype.card (K j) = p ^ dimensions j)
    (total : (∑ j, dimensions j) = e * b)
    (indices : ∀ j, Fintype.card (I j) ≤ H) :
    Fintype.card (CoverColor P D N F K I) ≤
      Fintype.card D * Fintype.card N *
      (p ^ Fintype.card J).descFactorial (Fintype.card P) *
      (p * Fintype.card P * (Fintype.card P - 1) * H) ^ Fintype.card J * (p ^ e) ^ b := by
  have hm : (∏ j, Fintype.card (K j)) = (p ^ e) ^ b := by
    simpa only [Fintype.card_pi] using multiplier_card_label_dimension K p e b dimensions sizes total
  have hb := coverColor_card_le (P := P) (D := D) (N := N) (F := F) K I H indices
  rw [base_size, hm] at hb
  simpa only [mul_assoc] using hb

end Suspension.Transfer
