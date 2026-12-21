import Suspension.Central

set_option autoImplicit false

namespace Suspension.Central

noncomputable section

variable {H k : Type} [Group H] [AddCommGroup k]

/-- The range of an additive central subgroup is normal. -/
theorem central_range_normal (ζ : Multiplicative k →* H)
    (hcentral : ∀ (a : Multiplicative k) (h : H), ζ a * h = h * ζ a) :
    ζ.range.Normal where
  conj_mem := by
    intro h hh g
    rcases hh with ⟨a,rfl⟩
    refine ⟨a, ?_⟩
    rw [← hcentral a g]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- A set mapping bijectively to the additive parameter supplies a genuine section. -/
theorem parameter_section_exists (π : H →* Multiplicative k) (S : Set H)
    (hS : Function.Bijective (fun h : S => (π (h : H)).toAdd)) :
    ∃ s : k → H, (∀ a, π (s a) = .ofAdd a) ∧ Set.range s = S := by
  let e : S ≃ k := Equiv.ofBijective (fun h : S => (π (h : H)).toAdd) hS
  let s : k → H := fun a => (e.symm a : H)
  refine ⟨s, ?_, ?_⟩
  · intro a
    apply Multiplicative.toAdd.injective
    exact e.apply_symm_apply a
  · ext h
    constructor
    · rintro ⟨a,rfl⟩
      exact (e.symm a).property
    · intro hh
      refine ⟨e ⟨h,hh⟩, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨h,hh⟩)

/-- Ordinary central-subgroup hypotheses yield all data for the central reduction. -/
theorem quotient_data_exists
    (π : H →* Multiplicative k) (S : Set H)
    (hS : Function.Bijective (fun h : S => (π (h : H)).toAdd))
    (ζ : Multiplicative k →* H) (hinj : Function.Injective ζ)
    (hcentral : ∀ (a : Multiplicative k) (h : H), ζ a * h = h * ζ a)
    (hkernel : ∀ a, π (ζ a) = 1) :
    ∃ (G : Type) (iG : Group G),
      letI : Group G := iG
      ∃ (D : Data H G k) (πbar : G →* Multiplicative k) (s : k → H),
        (∀ h, πbar (D.projection h) = π h) ∧
        (∀ a, πbar (D.projection (s a)) = .ofAdd a) ∧
        Set.range s = S ∧ (Finite H → Finite G) := by
  let : ζ.range.Normal := central_range_normal ζ hcentral
  let G := H ⧸ ζ.range
  let φ : H →* G := QuotientGroup.mk' ζ.range
  let τ : G → H := Function.surjInv (QuotientGroup.mk'_surjective ζ.range)
  let D : Data H G k := {
    projection := φ
    sectionMap := τ
    section_rightInverse := Function.surjInv_eq (QuotientGroup.mk'_surjective ζ.range)
    centralMap := ζ
    central_injective := hinj
    central_commute := fun a h => hcentral (.ofAdd a) h
    kernel_exact := by
      intro h
      constructor
      · intro hh
        obtain ⟨a,ha⟩ := (QuotientGroup.eq_one_iff h).mp hh
        exact ⟨a.toAdd,ha⟩
      · rintro ⟨a,ha⟩
        exact (QuotientGroup.eq_one_iff h).mpr ⟨.ofAdd a,ha⟩ }
  have hle : ζ.range ≤ π.ker := by
    rintro h ⟨a,rfl⟩
    exact hkernel a
  let πbar : G →* Multiplicative k := QuotientGroup.lift ζ.range π hle
  obtain ⟨s,hs,hrange⟩ := parameter_section_exists π S hS
  refine ⟨G, inferInstance, D, πbar, s, ?_, ?_, hrange, ?_⟩
  · intro h
    exact QuotientGroup.lift_mk' ζ.range hle h
  · intro a
    change π (s a) = .ofAdd a
    exact hs a
  · intro hfinite
    let : Finite H := hfinite
    infer_instance

end
end Suspension.Central
