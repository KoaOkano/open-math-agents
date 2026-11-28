import FormalConjectures.ErdosProblems.«142»

/-!
# Finite witnesses for progression-free subsets of an interval

Bit `x` of each natural number below records whether the point `x` is selected.
Intersecting shifts by the step marks all possible starting points. The proofs
check the size and all positive-step intersections against the pinned definition
of the extremal function. The construction was seeded with finite sets published
by Fausto A. C. Cariboni and participants in the Left to Solve Erdős #142 event.
-/

namespace KoaOkano.ProgressionWitness

open Erdos142

private def starts (mask step : ℕ) : ℕ → ℕ
  | 0 => mask
  | t + 1 => starts mask step t &&& (mask >>> ((t + 1) * step))

private theorem marked_start {mask step a t : ℕ}
    (h : ∀ j ≤ t, mask.testBit (a + j * step) = true) :
    (starts mask step t).testBit a = true := by
  induction t with
  | zero => simpa [starts] using h 0 (by omega)
  | succ t ih =>
    have hprev := ih (fun j hj => h j (by omega))
    have hlast := h (t + 1) (by omega)
    simpa [starts, hprev, Nat.add_comm] using hlast

private def points (N mask : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x => mask.testBit x = true)

/-- A zero intersection for every step certifies an actual progression-free subset. -/
theorem certificate {N k size mask : ℕ} (hk : 1 < k)
    (count : (points N mask).card = size)
    (clear : ∀ d : Fin N, starts mask (d.val + 1) (k - 1) = 0) :
    size ≤ r k N := by
  classical
  rw [← count]
  change (points N mask).card ≤ sSup _
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  refine ⟨points N mask, Finset.filter_subset _ _, ?_, rfl⟩
  rintro T hsub ⟨a, d, hcard, hterms⟩
  have term (i : ℕ) (hi : i < k) :
      a + i * d ∈ Finset.Icc 1 N ∧ mask.testBit (a + i * d) = true := by
    have hx : a + i * d ∈ points N mask := by
      apply hsub
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    exact Finset.mem_filter.mp hx
  by_cases hd : d = 0
  · have ht : T = {a} := by
      rw [hterms, hd]
      ext x
      constructor
      · rintro ⟨i, _, rfl⟩
        simp
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
    simpa [ht] using hcard.symm.le
  · have hu := (Finset.mem_Icc.mp (term 1 hk).1).2
    simp only [one_mul] at hu
    let i : Fin N := ⟨d - 1, by omega⟩
    have he : i.val + 1 = d := by dsimp [i]; omega
    have hempty := clear i
    rw [he] at hempty
    have hbit := marked_start (a := a) (t := k-1) (mask := mask) (step := d)
      (fun j hj => (term j (by omega)).2)
    simp [hempty] at hbit

theorem four_153 : 61 ≤ r 4 153 :=
  certificate (mask := 19703467579924657412603092942301318973245622126)
    (by decide) (by decide) (by decide)

theorem four_149 : 61 ≤ r 4 149 :=
  certificate (mask := 1213055711209555209569765077164901522427544430)
    (by decide) (by decide) (by decide)

theorem four_153_sixty_two : 62 ≤ r 4 153 :=
  certificate (mask := 16166028187017467835195225685501451649676876250)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem diagonal_15 : 170 ≤ r 15 185 :=
  certificate (mask := 0x1fff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffc)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem diagonal_21 : 362 ≤ r 21 383 :=
  certificate (mask := 0x7ffff7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffbffff7fffeffffdffffc)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem diagonal_25 : 530 ≤ r 25 555 :=
  certificate (mask := 0x7fffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffc)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem diagonal_33 : 962 ≤ r 33 995 :=
  certificate (mask := 0x7fffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffc)
    (by decide) (by decide +kernel) (by decide +kernel)

end KoaOkano.ProgressionWitness
