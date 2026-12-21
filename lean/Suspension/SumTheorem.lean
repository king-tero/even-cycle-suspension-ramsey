import Suspension.Cover
import Suspension.Charts
import Suspension.Blocks

set_option autoImplicit false

namespace Suspension

open scoped BigOperators
open Transfer

def transferConstant (p r g b : ℕ) : ℕ :=
  Charts.chartCount g b r * (p^(r-1)).descFactorial r *
    (p*r*(r-1)*blockMapCount (r-1) g b)^(r-1)

/-- The sum transfer gives a genuine coloring of every unordered uniform edge. -/
theorem transfer_for_sums
    (k : Type) [Field k] [Fintype k] [DecidableEq k]
    (p e g b r B : ℕ) [Fact p.Prime]
    (hcard : Fintype.card k = p^e) (hg : 0 < g) (hb : 0 < b) (hr : 2 ≤ r)
    (hq : Charts.chartCount g b r ≤ p^e) (hblocks : r-1 ≤ e*b)
    {W : Type*} (pattern : (Fin r → W) → Prop)
    (pattern_injective : ∀ edge, pattern edge → Function.Injective edge)
    (admissible : Fin B → (Fin r → (Fin g → k)) → Prop)
    (target : Fin B → (Fin r → (Fin g → k)) → (Fin b → k))
    (admissible_cover : ∀ u, ∃ ν, admissible ν u)
    (target_free : ∀ ν, PatternFree pattern (PartiteRelation (admissible ν) (target ν))) :
    ∃ (C : Type) (fin : Fintype C)
      (coloring : UniformEdge (Fin r) (Fin (g+b) → k) → C),
      NoMonochromatic pattern pattern_injective coloring ∧
      @Fintype.card C fin ≤ transferConstant p r g b * B * (p^e)^b ∧
      Fintype.card (Fin (g+b) → k) = (p^e)^(g+b) := by
  classical
  let s := Fintype.card (Fin r) - 1
  have hs : 0 < s := by simpa [s] using (show 0 < r-1 by omega)
  have heb : s ≤ e*b := by simpa [s] using hblocks
  obtain ⟨data⟩ := exists_blocks k p e g b s hcard hs hg hb heb
  let : ∀ j, Field (data.K j) := data.fieldK
  let : ∀ j, Fintype (data.K j) := data.fintypeK
  let : ∀ j, Algebra (ZMod p) (data.K j) := data.algebraK
  let : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.mp
    (by simpa only [Fintype.card_fin] using (show 1 < r by omega))
  obtain ⟨charts, hcharts⟩ := Charts.separating_charts (k := k) g b r hg hb
    (by simpa only [hcard] using hq)
  let I : Fin s → Type := fun _ => Fin (blockMapCount s g b)
  obtain ⟨coloring, hcoloring, hcount⟩ := transfer_ordinary_coloring data.K I charts
    (fun emb => hcharts emb emb.injective) data.χ data.β data.δ data.hδ data.h data.sep
    admissible target admissible_cover pattern pattern_injective target_free
  let C := CoverColor (Fin r) (Fin (Charts.chartCount g b r)) (Fin B) (ZMod p) data.K I
  have hbound := coverColor_card_bound_dimensions
    (P := Fin r) (D := Fin (Charts.chartCount g b r)) (N := Fin B) (F := ZMod p)
    data.K I p e b (blockMapCount s g b) data.dimensions
    (ZMod.card p) data.sizes data.total (fun _ => by simp [I])
  refine ⟨C, inferInstance, coloring, hcoloring, ?_, ?_⟩
  · convert hbound using 1
    simp only [transferConstant, s, Fintype.card_fin]
    ring
  · simp only [Fintype.card_fun, Fintype.card_fin, hcard]

end Suspension
