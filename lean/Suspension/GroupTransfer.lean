import Suspension.SumTheorem
import Suspension.Central
import Suspension.Pattern

set_option autoImplicit false

namespace Suspension

open scoped BigOperators
open Transfer

def lastIndex {r : ℕ} (hr : 0 < r) : Fin r := ⟨r-1, by omega⟩

theorem orderedProd_last_mul {H : Type*} [Group H] {r : ℕ} (hr : 0 < r)
    (f : Fin r → H) (ν : H) :
    Product.orderedProd (fun i => f i * if i = lastIndex hr then ν else 1) =
      Product.orderedProd f * ν := by
  cases r with
  | zero => omega
  | succ n =>
      simp only [Product.orderedProd, List.ofFn_succ', List.prod_concat]
      have ht : (fun i : Fin n => f i.castSucc *
          if i.castSucc = lastIndex hr then ν else 1) = fun i => f i.castSucc := by
        funext i
        have hi : i.castSucc ≠ lastIndex hr := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc, lastIndex, Nat.add_sub_cancel] at hv
          omega
        simp [hi]
      rw [ht]
      have hl : lastIndex hr = Fin.last n := by ext; simp [lastIndex]
      simp [hl, mul_assoc]

def multiplyLast {H : Type*} [Group H] {r : ℕ} (hr : 0 < r) (ν : H)
    (v : Fin r × H) : Fin r × H :=
  (v.1, v.2 * if v.1 = lastIndex hr then ν else 1)

theorem multiplyLast_injective {H : Type*} [Group H] {r : ℕ} (hr : 0 < r) (ν : H) :
    Function.Injective (multiplyLast hr ν) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hij : i = j := congrArg Prod.fst he
  subst j
  have hxy := congrArg Prod.snd he
  have h : x = y := mul_right_cancel hxy
  subst y
  rfl

theorem productTuple_translate_free {H W : Type*} [Group H] {r : ℕ}
    (hr : 0 < r) (s : Set H) (ν : H) (pattern : (Fin r → W) → Prop)
    (hfree : PatternFree pattern (ProductTupleRelation s)) :
    PatternFree pattern (ProductTupleRelation {x | x * ν⁻¹ ∈ s}) := by
  apply patternFree_pullback pattern _ _ (multiplyLast hr ν⁻¹)
    (multiplyLast_injective hr ν⁻¹) ?_ hfree
  intro edge he
  obtain ⟨π, hπ, hp⟩ := he
  refine ⟨π, ?_, ?_⟩
  · exact hπ
  · change Product.orderedProd
      (fun i => (edge (π i)).2 * if (edge (π i)).1 = lastIndex hr then ν⁻¹ else 1) ∈ s
    simp_rw [hπ]
    rw [orderedProd_last_mul]
    exact hp

def singletonLabelEquiv {k : Type*} [AddCommGroup k] : (Fin 1 → k) ≃+ k where
  toFun f := f 0
  invFun a := fun _ => a
  left_inv f := by funext i; exact congrArg f (Fin.eq_zero i).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

noncomputable def centralVertexEquiv {H G k U : Type*} [Group H] [Group G] [AddCommGroup k]
    (D : Central.Data H G k) (base : U ≃ G) (r : ℕ) :
    (Fin r × (U × (Fin 1 → k))) ≃ (Fin r × H) :=
  Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr base singletonLabelEquiv.toEquiv).trans
    D.coordinatesEquiv)

theorem central_sum_system_free {H G k U W : Type*}
    [Group H] [Group G] [AddCommGroup k] {r : ℕ} (hr : 0 < r)
    (D : Central.Data H G k) (base : U ≃ G)
    (π : G →* Multiplicative k) (s : k → H)
    (hs : ∀ a, π (D.projection (s a)) = .ofAdd a)
    (ν : π.ker) (νhat : H) (hνhat : D.projection νhat = ν)
    (admissible : (Fin r → U) → Prop) (threshold : (Fin r → U) → k)
    (hthreshold : ∀ u, admissible u →
      Central.orderedProduct (fun i => D.sectionMap (base (u i))) =
        s ((π (Central.orderedProduct (fun i => base (u i)))).toAdd) * νhat *
          D.label (-threshold u))
    (pattern : (Fin r → W) → Prop)
    (hfree : PatternFree pattern (ProductTupleRelation (Set.range s))) :
    PatternFree pattern (PartiteRelation admissible (fun u (_ : Fin 1) => threshold u)) := by
  have htranslate := productTuple_translate_free hr (Set.range s) νhat pattern hfree
  apply patternFree_pullback pattern _ _ (centralVertexEquiv D base r)
    (centralVertexEquiv D base r).injective ?_ htranslate
  intro edge hedge
  obtain ⟨η, hη, hadm, hsum⟩ := hedge
  let u : Fin r → U := fun i => (edge (η i)).2.1
  let labels : Fin r → k := fun i => (edge (η i)).2.2 0
  have ht : (∑ i, labels i) = threshold u := by
    have hh := congrFun hsum (0 : Fin 1)
    simpa only [Finset.sum_apply] using hh
  have hν : π (D.projection νhat) = 1 := by rw [hνhat]; exact ν.property
  obtain ⟨a, ha⟩ := (Central.orderedProduct_mem_translate_iff D π s hs νhat hν
    (fun i => D.sectionMap (base (u i))) labels
    ((π (Central.orderedProduct (fun i => base (u i)))).toAdd)
    (threshold u) (hthreshold u hadm)).mpr ht
  refine ⟨η, ?_, ?_⟩
  · exact hη
  · change Central.orderedProduct (fun i => D.sectionMap (base (u i)) * D.label (labels i)) *
      νhat⁻¹ ∈ Set.range s
    refine ⟨a, ?_⟩
    rw [ha]
    simp [mul_assoc]

def mapUniformEdge {P V Z : Type*} [Fintype P] (f : V ≃ Z)
    (edge : UniformEdge P V) : UniformEdge P Z :=
  ⟨edge.val.map f.toEmbedding, by rw [Finset.card_map, edge.property]⟩

theorem mapUniformEdge_embedding {P V Z : Type*} [Fintype P]
    [DecidableEq V] [DecidableEq Z] (f : V ≃ Z) (edge : P ↪ V) :
    mapUniformEdge f (edgeOfEmbedding edge) = edgeOfEmbedding (edge.trans f.toEmbedding) := by
  apply Subtype.ext
  simp [mapUniformEdge, edgeOfEmbedding, Finset.map_eq_image, Finset.image_image,
    Function.comp_def]

theorem noMonochromatic_equiv {P V Z W C : Type*} [Fintype P]
    [DecidableEq V] [DecidableEq Z] (f : V ≃ Z)
    (pattern : (P → W) → Prop) (hp : ∀ edge, pattern edge → Function.Injective edge)
    (coloring : UniformEdge P Z → C) (hfree : NoMonochromatic pattern hp coloring) :
    NoMonochromatic pattern hp (fun edge => coloring (mapUniformEdge f edge)) := by
  intro hmono
  obtain ⟨g, c, hc⟩ := hmono
  apply hfree
  refine ⟨g.trans f.toEmbedding, c, ?_⟩
  intro edge hedge
  have h := hc edge hedge
  change coloring (mapUniformEdge f
    (edgeOfEmbedding ((⟨edge, hp edge hedge⟩ : P ↪ W).trans g))) = c at h
  rw [mapUniformEdge_embedding] at h
  exact h

/-- Central quotient coordinates turn product-free systems into ordinary colorings. -/
theorem central_group_transfer
    (H G k : Type) [Group H] [Group G] [Fintype H] [DecidableEq H]
    [Field k] [Fintype k] [DecidableEq k]
    (D : Central.Data H G k) (π : G →* Multiplicative k) (s : k → H)
    (hs : ∀ x, π (D.projection (s x)) = .ofAdd x)
    (p e a r : ℕ) [Fact p.Prime] (hcard : Fintype.card k = p^e)
    (hH : Fintype.card H = (p^e)^a) (ha : 2 ≤ a) (hr : 3 ≤ r)
    (hq : (a-1)*Nat.choose r 2+1 ≤ p^e) (he : r-1 ≤ e)
    {W : Type*} (pattern : (Fin r → W) → Prop)
    (pattern_injective : ∀ edge, pattern edge → Function.Injective edge)
    (product_free : PatternFree pattern (ProductTupleRelation (Set.range s))) :
    ∃ (C : Type) (fin : Fintype C) (coloring : UniformEdge (Fin r) H → C),
      NoMonochromatic pattern pattern_injective coloring ∧
      @Fintype.card C fin ≤ transferConstant p r (a-1) 1 * (p^e)^(a-1) := by
  classical
  let : Finite G := Finite.of_surjective D.projection
    (fun u => ⟨D.sectionMap u, D.section_rightInverse u⟩)
  let : Fintype G := Fintype.ofFinite G
  let q := p^e
  have hqpos : 0 < q := by
    have hpos : 0 < Fintype.card k := Fintype.card_pos
    simpa only [hcard] using hpos
  have hcoords : q^a = Fintype.card G * q := by
    simpa only [Nat.card_eq_fintype_card, hH, hcard] using D.card_coordinates
  have hpow : q^a = q^(a-1)*q := by
    rw [← pow_succ]
    congr 1
    omega
  have hG : Fintype.card G = q^(a-1) :=
    Nat.eq_of_mul_eq_mul_right hqpos (hcoords.symm.trans hpow)
  have hkNat : Nat.card k = q := by simpa only [Nat.card_eq_fintype_card] using hcard
  have hHNat : Nat.card H = q^a := by simpa only [Nat.card_eq_fintype_card] using hH
  have hindexNat := Central.card_indices_power D π (fun x => D.projection (s x)) hs
    q a hqpos ha hHNat hkNat hkNat
  have hindex : Fintype.card π.ker = q^(a-2) := by
    simpa only [Nat.card_eq_fintype_card] using hindexNat
  let base : (Fin (a-1) → k) ≃ G := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_fin, hcard]
    exact hG.symm)
  let indices : Fin (q^(a-2)) ≃ π.ker := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, hindex])
  let lift : Fin (q^(a-2)) → H := fun ν => D.sectionMap (indices ν)
  let admissible := fun (ν : Fin (q^(a-2))) (u : Fin r → (Fin (a-1) → k)) =>
    Central.orderedProduct (fun i => base (u i)) ∈
      Central.translate π (fun x => D.projection (s x)) (indices ν)
  have covered : ∀ u, ∃ ν, admissible ν u := by
    intro u
    obtain ⟨ν, hν, _⟩ := Central.translate_partition π (fun x => D.projection (s x)) hs
      (Central.orderedProduct (fun i => base (u i)))
    refine ⟨indices.symm ν, ?_⟩
    simpa only [admissible, Equiv.apply_symm_apply] using hν
  have thresholds : ∀ (ν : Fin (q^(a-2))) (u : Fin r → (Fin (a-1) → k)),
      ∃ t : k, admissible ν u →
        Central.orderedProduct (fun i => D.sectionMap (base (u i))) =
          s ((π (Central.orderedProduct (fun i => base (u i)))).toAdd) * lift ν * D.label (-t) := by
    intro ν u
    by_cases hadm : admissible ν u
    · obtain ⟨t, ht, _⟩ := Central.admissible_threshold_unique D π s hs (indices ν)
        (lift ν) (D.section_rightInverse _) (fun i => base (u i)) hadm
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hadm h).elim⟩
  choose threshold hthreshold using thresholds
  have systems_free : ∀ ν, PatternFree pattern
      (PartiteRelation (admissible ν) (fun u (_ : Fin 1) => threshold ν u)) := by
    intro ν
    exact central_sum_system_free (by omega : 0 < r) D base π s hs (indices ν) (lift ν)
      (D.section_rightInverse _) (admissible ν) (threshold ν) (hthreshold ν) pattern product_free
  obtain ⟨C, fin, coloring, hcoloring, hbound, hvertices⟩ :=
    transfer_for_sums k p e (a-1) 1 r (q^(a-2)) hcard (by omega) (by omega)
      (by omega) (by simpa only [Charts.chartCount, Nat.add_sub_cancel] using hq)
      (by simpa only [mul_one] using he) pattern pattern_injective
      admissible (fun ν u _ => threshold ν u) covered systems_free
  let : Fintype C := fin
  have hvertices' : Fintype.card (Fin ((a-1)+1) → k) = q^a := by
    simpa only [show a-1+1=a by omega] using hvertices
  let coord : H ≃ (Fin ((a-1)+1) → k) := Fintype.equivOfCardEq (hH.trans hvertices'.symm)
  refine ⟨C, fin, (fun edge => coloring (mapUniformEdge coord edge)),
    noMonochromatic_equiv coord pattern pattern_injective coloring hcoloring, ?_⟩
  have hp : q^(a-2)*q = q^(a-1) := by
    rw [← pow_succ]
    congr 1
    omega
  calc
    _ ≤ transferConstant p r (a-1) 1 * q^(a-2) * q := by
      simpa only [pow_one] using hbound
    _ = _ := by rw [mul_assoc, hp]

end Suspension
