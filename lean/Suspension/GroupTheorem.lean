import Suspension.GroupTransfer
import Suspension.Quotient

set_option autoImplicit false

namespace Suspension

open Transfer

lemma suspended_injective {V : Type*} (F : SimpleGraph V) (r : ℕ)
    (edge : Fin r → (Fin (r-2) ⊕ V)) (h : suspended F r edge) :
    Function.Injective edge := h.1

/-- An excluded graph without isolated vertices necessarily has an edge. -/
lemma edge_of_excluded {V H : Type*} [Group H] (F : SimpleGraph V) (S : Set H)
    (hnoisolates : ∀ v, ∃ w, F.Adj v w)
    (hfree : ¬ SimpleGraph.IsContained F (Product.gamma S)) :
    ∃ x y, F.Adj x y := by
  by_contra h
  have absurdV (v : V) : False := h ⟨v,hnoisolates v⟩
  apply hfree
  exact ⟨{ toHom := { toFun := fun v => (absurdV v).elim,
                      map_rel' := fun {v} => (absurdV v).elim },
           injective' := fun {v} => (absurdV v).elim }⟩

/-- The central-coordinate proposition for unordered edges, with the full colour bound. -/
theorem suspension_coloring
    {H k : Type} [Group H] [Fintype H] [DecidableEq H]
    [Field k] [Fintype k] [DecidableEq k]
    (p e a r : ℕ) [Fact p.Prime] (hcard : Fintype.card k = p^e)
    (hH : Fintype.card H = (p^e)^a) (ha : 2 ≤ a) (hr : 3 ≤ r)
    (hq : (a-1)*Nat.choose r 2+1 ≤ p^e) (he : r-1 ≤ e)
    (π : H →* Multiplicative k) (S : Set H)
    (hS : Function.Bijective (fun h : S => (π (h : H)).toAdd))
    (ζ : Multiplicative k →* H) (hinj : Function.Injective ζ)
    (hcentral : ∀ (x : Multiplicative k) (h : H), ζ x * h = h * ζ x)
    (hkernel : ∀ x, π (ζ x) = 1)
    {V : Type*} (F : SimpleGraph V)
    (hnoisolates : ∀ v, ∃ w, F.Adj v w)
    (hfree : ¬ SimpleGraph.IsContained F (Product.gamma S)) :
    ∃ (C : Type) (fin : Fintype C) (coloring : UniformEdge (Fin r) H → C),
      NoMonochromatic (suspended F r) (suspended_injective F r) coloring ∧
      @Fintype.card C fin ≤ transferConstant p r (a-1) 1 * (p^e)^(a-1) := by
  obtain ⟨G,iG,D,πbar,s,_,hs,himage,_⟩ :=
    Central.quotient_data_exists π S hS ζ hinj hcentral hkernel
  refine central_group_transfer H G k D πbar s hs p e a r hcard hH ha hr hq he
    (suspended F r) (suspended_injective F r) ?_
  rw [himage]
  exact productTupleRelation_patternFree F S r hr hnoisolates
    (edge_of_excluded F S hnoisolates hfree) hfree

end Suspension
