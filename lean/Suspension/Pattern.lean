import Suspension.Product
import Suspension.Cover

set_option autoImplicit false

namespace Suspension

variable {H V : Type*} [Group H]

def ProductTupleRelation {H : Type*} [Group H] {r : ℕ}
    (S : Set H) (e : Fin r → Fin r × H) : Prop :=
  ∃ π : Fin r ≃ Fin r, (∀ i, (e (π i)).1 = i) ∧
    Product.orderedProd (fun i => (e (π i)).2) ∈ S

def suspended {V : Type*} (F : SimpleGraph V) (r : ℕ)
    (e : Fin r → (Fin (r-2) ⊕ V)) : Prop :=
  Function.Injective e ∧ ∃ x y, F.Adj x y ∧
    Set.range e = Set.range Sum.inl ∪ {Sum.inr x, Sum.inr y}

def pairMap (x y : V) : Fin 2 → V := fun i => if i = 0 then x else y

lemma pairMap_injective (x y : V) (hxy : x ≠ y) : Function.Injective (pairMap x y) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pairMap]

def edgeDomain {r : ℕ} (hr : 2 ≤ r) : Fin r ≃ (Fin (r-2) ⊕ Fin 2) :=
  (finCongr (by omega : r = (r-2)+2)).trans finSumFinEquiv.symm

def edgeTuple {r : ℕ} (hr : 2 ≤ r) (x y : V) : Fin r → (Fin (r-2) ⊕ V) :=
  fun i => Sum.map id (pairMap x y) (edgeDomain hr i)

lemma edgeTuple_injective {r : ℕ} (hr : 2 ≤ r) (x y : V) (hxy : x ≠ y) :
    Function.Injective (edgeTuple hr x y) :=
  ((Sum.map_injective).mpr ⟨Function.injective_id, pairMap_injective x y hxy⟩).comp
    (edgeDomain hr).injective

lemma edgeTuple_range {r : ℕ} (hr : 2 ≤ r) (x y : V) :
    Set.range (edgeTuple hr x y) = Set.range Sum.inl ∪ {Sum.inr x, Sum.inr y} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases hi : edgeDomain hr i with
    | inl a => simp [edgeTuple, hi]
    | inr a => fin_cases a <;> simp [edgeTuple, hi, pairMap]
  · intro hz
    rcases hz with hz | hz
    · obtain ⟨a,rfl⟩ := hz
      exact ⟨(edgeDomain hr).symm (Sum.inl a), by simp [edgeTuple]⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨(edgeDomain hr).symm (Sum.inr 0), by simp [edgeTuple,pairMap]⟩
      · exact ⟨(edgeDomain hr).symm (Sum.inr 1), by simp [edgeTuple,pairMap]⟩

lemma edgeTuple_suspended (F : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    {x y : V} (hxy : F.Adj x y) : suspended F r (edgeTuple hr x y) :=
  ⟨edgeTuple_injective hr x y hxy.ne, x, y, hxy, edgeTuple_range hr x y⟩

lemma ordered_suspended_edge (F : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    (S : Set H) (f : (Fin (r-2) ⊕ V) → Fin r × H)
    (hedges : ∀ e, suspended F r e → ProductTupleRelation S (fun i => f (e i)))
    {x y : V} (hxy : F.Adj x y) :
    ∃ d : Fin r → (Fin (r-2) ⊕ V),
      (∀ i, (f (d i)).1 = i) ∧
      Set.range d = Set.range Sum.inl ∪ {Sum.inr x, Sum.inr y} ∧
      Product.orderedProd (fun i => (f (d i)).2) ∈ S := by
  obtain ⟨π,hπ,hprod⟩ := hedges (edgeTuple hr x y) (edgeTuple_suspended F hr hxy)
  refine ⟨fun i => edgeTuple hr x y (π i), hπ, ?_, hprod⟩
  change Set.range (edgeTuple hr x y ∘ π) = _
  rw [Set.range_comp (edgeTuple hr x y) π, Equiv.range_eq_univ, Set.image_univ]
  exact edgeTuple_range hr x y

lemma edge_role_injective (F : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    (S : Set H) (f : (Fin (r-2) ⊕ V) → Fin r × H)
    (hedges : ∀ e, suspended F r e → ProductTupleRelation S (fun i => f (e i)))
    {x y : V} (hxy : F.Adj x y) :
    Set.InjOn (fun u => (f u).1) (Set.range Sum.inl ∪ {Sum.inr x,Sum.inr y}) := by
  obtain ⟨d,hd,hdr,_⟩ := ordered_suspended_edge F hr S f hedges hxy
  rw [← hdr]
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
  have heq : i=j := by simpa only [hd] using hij
  exact congrArg d heq

theorem productTupleRelation_patternFree (F : SimpleGraph V) (S : Set H) (r : ℕ)
    (hr : 3 ≤ r) (hnoisolates : ∀ v, ∃ w, F.Adj v w)
    (hedge : ∃ x y, F.Adj x y)
    (hfree : ¬ SimpleGraph.IsContained F (Product.gamma S)) :
    Transfer.PatternFree (suspended F r) (ProductTupleRelation S) := by
  classical
  intro hcopy
  obtain ⟨f,hf,hedges⟩ := hcopy
  have hr2 : 2 ≤ r := by omega
  let role : (Fin (r-2) ⊕ V) → Fin r := fun u => (f u).1
  have hroles {x y : V} (hxy : F.Adj x y) := edge_role_injective F hr2 S f hedges hxy
  obtain ⟨a,b,hab,hij⟩ : ∃ a b, F.Adj a b ∧ role (Sum.inr a) < role (Sum.inr b) := by
    obtain ⟨a,b,hab⟩ := hedge
    have hne : role (Sum.inr a) ≠ role (Sum.inr b) := by
      intro heq
      have he := hroles hab (by simp) (by simp) heq
      exact hab.ne (Sum.inr_injective he)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a,b,hab,hlt⟩
    · exact ⟨b,a,hab.symm,hlt⟩
  let i := role (Sum.inr a)
  let j := role (Sum.inr b)
  obtain ⟨d0,hd0,hdr0,_⟩ := ordered_suspended_edge F hr2 S f hedges hab
  have havoid : ∀ v a, role (Sum.inr v) ≠ role (Sum.inl a) := by
    intro v a heq
    obtain ⟨w,hvw⟩ := hnoisolates v
    have he := hroles hvw (by simp) (Or.inl ⟨a,rfl⟩) heq
    cases he
  have hclass : ∀ v, role (Sum.inr v) = i ∨ role (Sum.inr v) = j := by
    intro v
    have hz : d0 (role (Sum.inr v)) ∈ Set.range Sum.inl ∪ {Sum.inr a,Sum.inr b} := by
      rw [← hdr0]
      exact Set.mem_range_self _
    rcases hz with hz | hz
    · obtain ⟨c,hc⟩ := hz
      exact (havoid v c ((hd0 _).symm.trans (congrArg role hc.symm))).elim
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · exact Or.inl ((hd0 _).symm.trans (congrArg role hz))
      · exact Or.inr ((hd0 _).symm.trans (congrArg role hz))
  have hunique : ∀ u v, role u = role v → role u ≠ i → role u ≠ j → u=v := by
    intro u v huv hui huj
    cases u with
    | inr u =>
      rcases hclass u with hu | hu
      · exact (hui hu).elim
      · exact (huj hu).elim
    | inl u =>
      cases v with
      | inr v =>
        rcases hclass v with hv | hv
        · exact (hui (huv.trans hv)).elim
        · exact (huj (huv.trans hv)).elim
      | inl v => exact hroles hab (Or.inl ⟨u,rfl⟩) (Or.inl ⟨v,rfl⟩) huv
  let base : Fin r → H := fun k => (f (d0 k)).2
  have hlink : ∀ x y, F.Adj x y → role (Sum.inr x) = i → role (Sum.inr y) = j →
      (Product.tupleLink S base i j).Adj (Sum.inl (f (Sum.inr x)).2)
        (Sum.inr (f (Sum.inr y)).2) := by
    intro x y hxy hx hy
    obtain ⟨d,hd,hdr,hprod⟩ := ordered_suspended_edge F hr2 S f hedges hxy
    have hfixed : ∀ k, k ≠ i → k ≠ j → (f (d k)).2 = base k := by
      intro k hki hkj
      have heq : d k = d0 k := hunique (d k) (d0 k)
        ((hd k).trans (hd0 k).symm)
        (fun he => hki ((hd k).symm.trans he))
        (fun he => hkj ((hd k).symm.trans he))
      simp only [base,heq]
    have hpre : ∀ u ∈ Set.range d, d (role u) = u := by
      intro u hu
      obtain ⟨k,rfl⟩ := hu
      rw [show role (d k) = k from hd k]
    have hdi : d i = Sum.inr x := by
      have he := hpre (Sum.inr x) (by rw [hdr]; simp)
      simpa only [hx] using he
    have hdj : d j = Sum.inr y := by
      have he := hpre (Sum.inr y) (by rw [hdr]; simp)
      simpa only [hy] using he
    change Product.orderedProd
      (Function.update (Function.update base i (f (Sum.inr x)).2) j (f (Sum.inr y)).2) ∈ S
    rw [Product.orderedProd_update_two base i j hij]
    have hprod_eq := Product.orderedProd_of_fixed base (fun k => (f (d k)).2) i j hij hfixed
    rw [hprod_eq,hdi,hdj] at hprod
    exact hprod
  let vertexMap : V → H ⊕ H := fun v =>
    if role (Sum.inr v) = i then Sum.inl (f (Sum.inr v)).2 else Sum.inr (f (Sum.inr v)).2
  have hinj : Function.Injective vertexMap := by
    intro v w heq
    by_cases hv : role (Sum.inr v) = i
    · by_cases hw : role (Sum.inr w) = i
      · simp only [vertexMap,ite_eq_left hv,ite_eq_left hw,Sum.inl.injEq] at heq
        exact Sum.inr_injective (hf (Prod.ext (hv.trans hw.symm) heq))
      · simp only [vertexMap,ite_eq_left hv,ite_eq_right hw,Sum.inl_ne_inr] at heq
    · by_cases hw : role (Sum.inr w) = i
      · simp only [vertexMap,ite_eq_right hv,ite_eq_left hw,Sum.inr_ne_inl] at heq
      · simp only [vertexMap,ite_eq_right hv,ite_eq_right hw,Sum.inr.injEq] at heq
        have hvj := (hclass v).resolve_left hv
        have hwj := (hclass w).resolve_left hw
        exact Sum.inr_injective (hf (Prod.ext (hvj.trans hwj.symm) heq))
  apply Product.tupleLink_free F S base i j hij hfree
  refine ⟨{ toHom := { toFun := vertexMap, map_rel' := ?_ }, injective' := hinj }⟩
  intro x y hxy
  have hne : role (Sum.inr x) ≠ role (Sum.inr y) := by
    intro heq
    have he := hroles hxy (by simp) (by simp) heq
    exact hxy.ne (Sum.inr_injective he)
  by_cases hx : role (Sum.inr x) = i
  · have hy : role (Sum.inr y) = j := (hclass y).resolve_left (fun hy => hne (hx.trans hy.symm))
    have hyi : role (Sum.inr y) ≠ i := fun hy => hne (hx.trans hy.symm)
    simpa only [vertexMap,ite_eq_left hx,ite_eq_right hyi] using hlink x y hxy hx hy
  · have hxj := (hclass x).resolve_left hx
    have hy : role (Sum.inr y) = i := (hclass y).resolve_right (fun hy => hne (hxj.trans hy.symm))
    simpa only [vertexMap,ite_eq_right hx,ite_eq_left hy] using (hlink y x hxy.symm hy hxj).symm

end Suspension
