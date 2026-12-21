import Mathlib

set_option autoImplicit false

namespace Suspension.Central

noncomputable section

variable {H G A : Type*} [Group H] [Group G] [AddCommGroup A]

/-- A quotient with an explicit section and an additive central kernel. -/
structure Data (H G A : Type*) [Group H] [Group G] [AddCommGroup A] where
  projection : H →* G
  sectionMap : G → H
  section_rightInverse : ∀ u, projection (sectionMap u) = u
  centralMap : Multiplicative A →* H
  central_injective : Function.Injective centralMap
  central_commute : ∀ (a : A) (h : H), centralMap (.ofAdd a) * h = h * centralMap (.ofAdd a)
  kernel_exact : ∀ h, projection h = 1 ↔ ∃ a : A, centralMap (.ofAdd a) = h

namespace Data

variable (D : Data H G A)

def label (a : A) : H := D.centralMap (.ofAdd a)

@[simp] theorem label_zero : D.label 0 = 1 := D.centralMap.map_one

@[simp] theorem label_add (a b : A) : D.label (a+b) = D.label a * D.label b :=
  D.centralMap.map_mul (.ofAdd a) (.ofAdd b)

@[simp] theorem label_neg (a : A) : D.label (-a) = (D.label a)⁻¹ :=
  D.centralMap.map_inv (.ofAdd a)

theorem label_injective : Function.Injective D.label := by
  intro a b h
  exact Multiplicative.ofAdd.injective (D.central_injective h)

@[simp] theorem projection_label (a : A) : D.projection (D.label a) = 1 :=
  (D.kernel_exact _).mpr ⟨a, rfl⟩

theorem label_commute (a : A) (h : H) : D.label a * h = h * D.label a :=
  D.central_commute a h

/-- Two elements in the same quotient fibre differ by a unique central label. -/
theorem fibre_unique (h b : H) (heq : D.projection h = D.projection b) :
    ∃! a : A, h = b * D.label a := by
  have hk : D.projection (b⁻¹*h) = 1 := by simp [heq]
  obtain ⟨a, ha⟩ := (D.kernel_exact _).mp hk
  refine ⟨a, ?_, ?_⟩
  · change h = b * D.label a
    change D.label a = b⁻¹*h at ha
    rw [ha]
    group
  · intro c hc
    apply D.label_injective
    apply mul_left_cancel (a := b)
    exact hc.symm.trans (by change D.label a = b⁻¹*h at ha; rw [ha]; group)

/-- Every element has a unique pair of quotient and central coordinates. -/
theorem coordinates_unique (h : H) :
    ∃! p : G × A, D.sectionMap p.1 * D.label p.2 = h := by
  obtain ⟨a, ha, _⟩ := D.fibre_unique h (D.sectionMap (D.projection h))
    (D.section_rightInverse _).symm
  refine ⟨(D.projection h,a), ha.symm, ?_⟩
  rintro ⟨u,b⟩ hb
  have hu : u = D.projection h := by
    have he := congrArg D.projection hb
    simpa only [map_mul, D.section_rightInverse, D.projection_label, mul_one] using he
  subst u
  have hba : b=a := D.label_injective (mul_left_cancel (hb.trans ha))
  subst b
  rfl

/-- The central-coordinate representation is a genuine equivalence of types. -/
def coordinatesEquiv : G × A ≃ H :=
  Equiv.ofBijective (fun p => D.sectionMap p.1 * D.label p.2) (by
    constructor
    · intro p q h
      obtain ⟨v, _, hv⟩ := D.coordinates_unique (D.sectionMap q.1 * D.label q.2)
      exact (hv p h).trans (hv q rfl).symm
    · intro h
      obtain ⟨p, hp, _⟩ := D.coordinates_unique h
      exact ⟨p,hp⟩)

include D in
theorem card_coordinates : Nat.card H = Nat.card G * Nat.card A := by
  rw [← Nat.card_congr D.coordinatesEquiv, Nat.card_prod]

/-- The sign convention used for the threshold in the paper. -/
theorem threshold_unique (b target : H) (heq : D.projection b = D.projection target) :
    ∃! t : A, b = target * D.label (-t) := by
  obtain ⟨a, ha, hu⟩ := D.fibre_unique b target heq
  refine ⟨-a, by simpa using ha, ?_⟩
  intro t ht
  have h := hu (-t) ht
  simpa using congrArg Neg.neg h

end Data

section Translates

variable {k : Type*} [AddCommGroup k]
variable (π : G →* Multiplicative k) (s : k → G)
variable (hs : ∀ a, π (s a) = .ofAdd a)

/-- Right translates of the chosen section, indexed by the kernel. -/
def translate (ν : π.ker) : Set G := {u | ∃ a : k, u = s a * ν}

include hs in
/-- Each group element has exactly one section label and one right-translate index. -/
theorem translate_coordinates_unique (u : G) :
    ∃! p : k × π.ker, s p.1 * p.2 = u := by
  let a : k := (π u).toAdd
  let ν : π.ker := ⟨(s a)⁻¹*u, by simp [hs, a]⟩
  refine ⟨(a,ν), by dsimp [ν]; group, ?_⟩
  rintro ⟨b,μ⟩ h
  have hba : b = a := by
    have hp := congrArg π h
    have ht := congrArg Multiplicative.toAdd hp
    have hμ : π (μ : G)=1 := μ.property
    simpa only [map_mul, hs, hμ, mul_one, toAdd_ofAdd] using ht
  subst b
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change (μ : G) = (s a)⁻¹*u
  rw [← h]
  group

include hs in
/-- These right translates form a partition, without a generation hypothesis. -/
theorem translate_partition (u : G) : ∃! ν : π.ker, u ∈ translate π s ν := by
  obtain ⟨⟨a,ν⟩, h, hu⟩ := translate_coordinates_unique π s hs u
  refine ⟨ν, ⟨a,h.symm⟩, ?_⟩
  rintro μ ⟨b,hb⟩
  exact congrArg Prod.snd (hu (b,μ) hb.symm)

def translateEquiv : k × π.ker ≃ G :=
  Equiv.ofBijective (fun p => s p.1 * p.2) (by
    constructor
    · intro p q h
      obtain ⟨v, _, hv⟩ := translate_coordinates_unique π s hs (s q.1 * q.2)
      exact (hv p h).trans (hv q rfl).symm
    · intro u
      obtain ⟨p,hp,_⟩ := translate_coordinates_unique π s hs u
      exact ⟨p,hp⟩)

include s hs in
/-- Exact index count in multiplicative form, including the infinite-cardinality convention. -/
theorem card_translates : Nat.card G = Nat.card k * Nat.card π.ker := by
  rw [← Nat.card_congr (translateEquiv π s hs), Nat.card_prod]

end Translates

/-- Exact number of right-translate indices, including the central fibre factor. -/
theorem card_indices {k : Type*} [AddCommGroup k] (D : Data H G A)
    (π : G →* Multiplicative k) (s : k → G)
    (hs : ∀ a, π (s a) = .ofAdd a) :
    Nat.card H = Nat.card A * Nat.card k * Nat.card π.ker := by
  rw [D.card_coordinates, card_translates π s hs]
  ring

/-- In the finite-field parameter regime the number of indices is q^(a-2). -/
theorem card_indices_power {k : Type*} [AddCommGroup k] (D : Data H G A)
    (π : G →* Multiplicative k) (s : k → G)
    (hs : ∀ a, π (s a) = .ofAdd a) (q n : ℕ) (hq : 0<q) (hn : 2≤n)
    (hH : Nat.card H=q^n) (hA : Nat.card A=q) (hk : Nat.card k=q) :
    Nat.card π.ker=q^(n-2) := by
  have h := card_indices D π s hs
  rw [hH, hA, hk] at h
  have hp : q^n = q*q*q^(n-2) := by
    calc
      q^n = q^((n-2)+2) := congrArg (fun j => q^j) (by omega)
      _ = q*q*q^(n-2) := by rw [pow_add]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq hq) (h.symm.trans hp)

/-- Products are taken in the prescribed order, even in a noncommutative group. -/
def orderedProduct {J : Type*} [Group J] {r : ℕ} (f : Fin r → J) : J :=
  (List.ofFn f).prod

theorem orderedProduct_succ {J : Type*} [Group J] {r : ℕ} (f : Fin (r+1) → J) :
    orderedProduct f = f 0 * orderedProduct (fun i => f i.succ) := by
  simp [orderedProduct, List.ofFn_succ]

theorem map_orderedProduct {J L : Type*} [Group J] [Group L]
    (f : J →* L) {r : ℕ} (v : Fin r → J) :
    f (orderedProduct v) = orderedProduct (fun i => f (v i)) := by
  simp only [orderedProduct, map_list_prod, List.map_ofFn, Function.comp_def]

/-- Central coordinates add while the quotient-coordinate factors keep their order. -/
theorem orderedProduct_labels (D : Data H G A) {r : ℕ}
    (b : Fin r → H) (a : Fin r → A) :
    orderedProduct (fun i => b i * D.label (a i)) =
      orderedProduct b * D.label (∑ i, a i) := by
  induction r with
  | zero => simp [orderedProduct]
  | succ r ih =>
    rw [orderedProduct_succ, orderedProduct_succ, Fin.sum_univ_succ, D.label_add, ih]
    calc
      (b 0 * D.label (a 0)) *
          (orderedProduct (fun i : Fin r => b i.succ) * D.label (∑ i : Fin r, a i.succ)) =
          b 0 * ((D.label (a 0) * orderedProduct (fun i : Fin r => b i.succ)) *
            D.label (∑ i : Fin r, a i.succ)) := by group
      _ = b 0 * ((orderedProduct (fun i : Fin r => b i.succ) * D.label (a 0)) *
            D.label (∑ i : Fin r, a i.succ)) := by rw [D.label_commute]
      _ = (b 0 * orderedProduct (fun i : Fin r => b i.succ)) *
          (D.label (a 0) * D.label (∑ i : Fin r, a i.succ)) := by group

/-- An admissible quotient tuple has a unique central threshold. -/
theorem admissible_threshold_unique
    {k : Type*} [AddCommGroup k] (D : Data H G A)
    (π : G →* Multiplicative k) (s : k → H)
    (hs : ∀ a, π (D.projection (s a)) = .ofAdd a)
    (ν : π.ker) (νhat : H) (hνhat : D.projection νhat=ν)
    {r : ℕ} (u : Fin r → G)
    (hadm : orderedProduct u ∈ translate π (fun a => D.projection (s a)) ν) :
    ∃! t : A, orderedProduct (fun i => D.sectionMap (u i)) =
      s ((π (orderedProduct u)).toAdd) * νhat * D.label (-t) := by
  obtain ⟨a,ha⟩ := hadm
  have hν : π (ν : G)=1 := ν.property
  have haindex : a=(π (orderedProduct u)).toAdd := by
    have h := congrArg π ha
    simp only [map_mul, hs, hν, mul_one] at h
    exact (congrArg Multiplicative.toAdd h).symm
  rw [← haindex]
  apply D.threshold_unique
  rw [map_orderedProduct]
  simp only [D.section_rightInverse, map_mul, hνhat]
  exact ha

/-- A prescribed threshold is exactly membership of the ordered product in the translate. -/
theorem orderedProduct_mem_translate_iff
    {k : Type*} [AddCommGroup k] (D : Data H G A)
    (π : G →* Multiplicative k) (s : k → H)
    (hs : ∀ a, π (D.projection (s a)) = .ofAdd a)
    (ν : H) (hν : π (D.projection ν)=1)
    {r : ℕ} (b : Fin r → H) (labels : Fin r → A) (a : k) (t : A)
    (hbase : orderedProduct b = s a * ν * D.label (-t)) :
    (∃ c : k, orderedProduct (fun i => b i * D.label (labels i)) = s c * ν) ↔
      ∑ i, labels i = t := by
  rw [orderedProduct_labels, hbase]
  constructor
  · rintro ⟨c,hc⟩
    have hp := congrArg (fun h => π (D.projection h)) hc
    simp only [map_mul, D.projection_label, hs, hν, mul_one] at hp
    have hac : a=c := congrArg Multiplicative.toAdd hp
    subst c
    have he : D.label (-t + ∑ i, labels i) = D.label 0 := by
      rw [D.label_add, D.label_zero]
      apply mul_left_cancel (a := s a * ν)
      simpa only [mul_assoc, mul_one] using hc
    have hz := D.label_injective he
    have hh := congrArg (fun z => t+z) hz
    simpa only [← add_assoc, add_neg_cancel, zero_add, add_zero] using hh
  · intro hsum
    refine ⟨a, ?_⟩
    rw [hsum, D.label_neg]
    group

/-- Central reduction for an admissible ordered tuple, with its unique additive threshold. -/
theorem central_reduction
    {k : Type*} [AddCommGroup k] (D : Data H G A)
    (π : G →* Multiplicative k) (s : k → H)
    (hs : ∀ a, π (D.projection (s a)) = .ofAdd a)
    (ν : π.ker) (νhat : H) (hνhat : D.projection νhat=ν)
    {r : ℕ} (u : Fin r → G)
    (hadm : orderedProduct u ∈ translate π (fun a => D.projection (s a)) ν) :
    ∃! t : A,
      orderedProduct (fun i => D.sectionMap (u i)) =
        s ((π (orderedProduct u)).toAdd) * νhat * D.label (-t) ∧
      ∀ labels : Fin r → A,
        (∃ c : k, orderedProduct (fun i => D.sectionMap (u i) * D.label (labels i)) =
          s c * νhat) ↔ ∑ i, labels i = t := by
  obtain ⟨t,ht,hu⟩ := admissible_threshold_unique D π s hs ν νhat hνhat u hadm
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · intro labels
    have hν : π (D.projection νhat)=1 := by rw [hνhat]; exact ν.property
    exact orderedProduct_mem_translate_iff D π s hs νhat hν
      (fun i => D.sectionMap (u i)) labels ((π (orderedProduct u)).toAdd) t ht
  · rintro t' ⟨ht',_⟩
    exact hu t' ht'

end
end Suspension.Central
