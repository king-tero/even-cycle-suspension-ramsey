import Mathlib

set_option autoImplicit false

namespace Suspension

open scoped BigOperators

def blockMapCount (s g b : ℕ) : ℕ := (2*s*g+b-1)/b

def blockDimension (N s : ℕ) (j : Fin s) : ℕ := N/s + if j.val < N%s then 1 else 0

lemma blockDimension_sum (N s : ℕ) (hs : 0 < s) :
    (∑ j : Fin s, blockDimension N s j) = N := by
  have hbonus : (∑ j : Fin s, if j.val < N%s then 1 else 0) = N%s := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < N%s then 1 else 0)]
    rw [Finset.sum_boole]
    have hfilter : (Finset.range s).filter (fun i => i < N%s) = Finset.range (N%s) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have hrem := Nat.mod_lt N hs
      omega
    rw [hfilter]
    simp
  simp only [blockDimension, Finset.sum_add_distrib]
  rw [hbonus]
  simpa using Nat.div_add_mod N s

lemma blockDimension_pos (N s : ℕ) (hs : 0 < s) (hN : s ≤ N) (j : Fin s) :
    0 < blockDimension N s j := by
  have hd : 0 < N/s := Nat.div_pos hN hs
  unfold blockDimension
  omega

lemma blockDimension_twice (N s : ℕ) (hs : 0 < s) (hN : s ≤ N) (j : Fin s) :
    N ≤ 2*s*blockDimension N s j := by
  have hd : 0 < N/s := Nat.div_pos hN hs
  have hrem := Nat.mod_lt N hs
  have hdiv := Nat.div_add_mod N s
  have hmul : s ≤ s*(N/s) := Nat.le_mul_of_pos_right s hd
  have hfirst : N ≤ 2*s*(N/s) := by nlinarith [hdiv,hrem,hmul]
  exact hfirst.trans (Nat.mul_le_mul_left (2*s) (Nat.le_add_right _ _))

lemma blockMapCount_bound (s g b : ℕ) (hb : 0 < b) :
    2*s*g ≤ b*blockMapCount s g b := by
  have hrem := Nat.mod_lt (2*s*g+b-1) hb
  have hdiv := Nat.div_add_mod (2*s*g+b-1) b
  unfold blockMapCount
  omega

lemma blockDimension_capacity (e g b s : ℕ) (hs : 0 < s) (hb : 0 < b)
    (heb : s ≤ e*b) (j : Fin s) :
    e*g ≤ blockDimension (e*b) s j * blockMapCount s g b := by
  have hfirst := Nat.mul_le_mul_right g (blockDimension_twice (e*b) s hs heb j)
  have hsecond := Nat.mul_le_mul_right (blockDimension (e*b) s j) (blockMapCount_bound s g b hb)
  have hchain : b*(e*g) ≤ b*(blockDimension (e*b) s j * blockMapCount s g b) := by
    nlinarith [hfirst,hsecond]
  exact Nat.le_of_mul_le_mul_left hchain hb

lemma blockMapCount_pos (s g b : ℕ) (hs : 0 < s) (hg : 0 < g) (hb : 0 < b) :
    0 < blockMapCount s g b := by
  have hn : 0 < 2*s*g := Nat.mul_pos (Nat.mul_pos (by omega) hs) hg
  have hbound := blockMapCount_bound s g b hb
  by_contra h
  have hz : blockMapCount s g b = 0 := Nat.eq_zero_of_not_pos h
  rw [hz, mul_zero] at hbound
  omega

lemma blockDimension_balanced (N s : ℕ) (i j : Fin s) :
    blockDimension N s i ≤ blockDimension N s j + 1 := by
  unfold blockDimension
  split_ifs <;> omega

structure Blocks (k : Type) [Field k] (p e g b s : ℕ) [Fact p.Prime] where
  K : Fin s → Type
  [fieldK : ∀ j, Field (K j)]
  [fintypeK : ∀ j, Fintype (K j)]
  [algebraK : ∀ j, Algebra (ZMod p) (K j)]
  χ : (Fin b → k) ≃+ (∀ j, K j)
  β : ∀ j, K j →ₗ[ZMod p] ZMod p
  δ : ∀ j, K j
  hδ : ∀ j, β j (δ j) = 1
  beta_ne : ∀ j, β j ≠ 0
  h : ∀ j, Fin (blockMapCount s g b) → (Fin g → k) → K j
  sep : ∀ j u v, u ≠ v → ∃ a, h j a u ≠ h j a v
  dimensions : Fin s → ℕ
  mapCount_pos : 0 < blockMapCount s g b
  dimensions_pos : ∀ j, 0 < dimensions j
  dimensions_balanced : ∀ i j, dimensions i ≤ dimensions j + 1
  sizes : ∀ j, Fintype.card (K j) = p ^ dimensions j
  total : (∑ j, dimensions j) = e*b

lemma nonempty_addEquiv_of_card_eq {F A B : Type} [Field F] [Fintype F]
    [AddCommGroup A] [Module F A] [Fintype A]
    [AddCommGroup B] [Module F B] [Fintype B]
    (hc : Fintype.card A = Fintype.card B) : Nonempty (A ≃+ B) := by
  have hp : Fintype.card F ^ Module.finrank F A =
      Fintype.card F ^ Module.finrank F B := by
    rw [← Module.card_eq_pow_finrank (K := F) (V := A),
      ← Module.card_eq_pow_finrank (K := F) (V := B)]
    exact hc
  have hr := Nat.pow_right_injective (show 2 ≤ Fintype.card F from Fintype.one_lt_card) hp
  obtain ⟨φ⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hr
  exact ⟨φ.toAddEquiv⟩

lemma exists_separating_maps {U K : Type} [Fintype U] [Fintype K] (H : ℕ)
    (hc : Fintype.card U ≤ Fintype.card K ^ H) :
    ∃ h : Fin H → U → K, ∀ u v, u ≠ v → ∃ a, h a u ≠ h a v := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card (Fin H → K) by simpa using hc)
  refine ⟨fun a u => f u a, ?_⟩
  intro u v huv
  by_contra h
  push Not at h
  exact huv (f.injective (funext h))

theorem exists_blocks (k : Type) [Field k] [Fintype k]
    (p e g b s : ℕ) [hp : Fact p.Prime]
    (hcard : Fintype.card k = p^e)
    (hs : 0 < s) (hg : 0 < g) (hb : 0 < b) (heb : s ≤ e*b) :
    Nonempty (Blocks k p e g b s) := by
  classical
  let dims : Fin s → ℕ := blockDimension (e*b) s
  have hdims : ∀ j, 0 < dims j := blockDimension_pos (e*b) s hs heb
  have htotal : (∑ j, dims j) = e*b := blockDimension_sum (e*b) s hs
  let K : Fin s → Type := fun j => GaloisField p (dims j)
  let : ∀ j, Field (K j) := fun j => inferInstance
  let : ∀ j, Fintype (K j) := fun j => Fintype.ofFinite (K j)
  let : ∀ j, Algebra (ZMod p) (K j) := fun j => inferInstance
  have hsizes : ∀ j, Fintype.card (K j) = p^(dims j) := by
    intro j
    exact (Nat.card_eq_fintype_card).symm.trans
      (GaloisField.card p (dims j) (Nat.ne_of_gt (hdims j)))
  let : CharP k p := charP_of_card_eq_prime_pow hcard
  let : Algebra (ZMod p) k := ZMod.algebra k p
  have hchi : Fintype.card (Fin b → k) = Fintype.card (∀ j, K j) := by
    rw [Fintype.card_fun, Fintype.card_pi]
    simp only [Fintype.card_fin, hsizes, hcard]
    rw [Finset.prod_pow_eq_pow_sum, htotal, pow_mul]
  obtain ⟨χ⟩ := nonempty_addEquiv_of_card_eq (F := ZMod p) hchi
  have hforms : ∀ j, ∃ β : K j →ₗ[ZMod p] ZMod p, β 1 = 1 := by
    intro j
    exact Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero : (1 : K j) ≠ 0)
  choose β hβ using hforms
  have hmaps : ∀ j, ∃ h : Fin (blockMapCount s g b) → (Fin g → k) → K j,
      ∀ u v, u ≠ v → ∃ a, h a u ≠ h a v := by
    intro j
    apply exists_separating_maps
    have hcap := blockDimension_capacity e g b s hs hb heb j
    have hpow := Nat.pow_le_pow_right hp.out.pos hcap
    simpa only [Fintype.card_fun, Fintype.card_fin, hcard, hsizes, ← pow_mul] using hpow
  choose h hsep using hmaps
  refine ⟨{
    K := K
    fieldK := inferInstance
    fintypeK := inferInstance
    algebraK := inferInstance
    χ := χ
    β := β
    δ := fun _ => 1
    hδ := hβ
    beta_ne := ?_
    h := h
    sep := hsep
    dimensions := dims
    mapCount_pos := blockMapCount_pos s g b hs hg hb
    dimensions_pos := hdims
    dimensions_balanced := blockDimension_balanced (e*b) s
    sizes := hsizes
    total := htotal
  }⟩
  intro j hz
  have hc := hβ j
  rw [hz] at hc
  exact zero_ne_one hc

end Suspension
