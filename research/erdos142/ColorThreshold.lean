import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2
import Mathlib.Combinatorics.Pigeonhole

/-! A finite pigeonhole argument and an analytic comparison for the event colour count. -/

namespace KoaOkano.Erdos142

open _root_.Erdos142 Filter

/-- The largest fibre forces a monochromatic progression once q r_k(N) < N. -/
theorem monochromatic_of_mul_lt {k N q : ℕ} (hk : 1 < k) (hq : q * r k N < N)
    (c : ℕ → Fin q) : ∃ a d : ℕ, 0 < d ∧
    ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a := by
  classical
  obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.Icc 1 N) (t := Finset.univ) (f := c)
    (fun _ _ => Finset.mem_univ _) (by simpa using hq)
  let S := (Finset.Icc 1 N).filter (fun x => c x = y)
  change r k N < S.card at hy
  by_contra hno
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rintro T hsub ⟨a, d, hcard, hterms⟩
    have hf (i : ℕ) (hi : i < k) : a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = y := by
      have hin : a + i * d ∈ S := by
        apply hsub
        rw [hterms]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
      exact Finset.mem_filter.mp hin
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
    · have ha : c a = y := by simpa using (hf 0 (by omega)).2
      exact (hno ⟨a, d, Nat.pos_of_ne_zero hd, fun i hi =>
        ⟨(hf i hi).1, (hf i hi).2.trans ha.symm⟩⟩).elim
  apply hy.not_ge
  change S.card ≤ sSup _
  refine le_csSup ?_ ⟨S, Finset.filter_subset _ _, hfree, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨A, hA, _, rfl⟩
  simpa using Finset.card_le_card hA

/-- The fifth logarithmic saving absorbs the fourth power of the rounded colour count. -/
theorem coloring_of_fifth_log_saving
    (density : ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C * N / Real.log (N : ℝ) ^ 5) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2.H1 := by
  intro k hk
  obtain ⟨C, hC⟩ := density k hk
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, ht.eventually (eventually_gt_atTop (max 1 (81 * C))),
      eventually_gt_atTop (0 : ℕ)] with N hb hlog hN
  let L := Real.log (N : ℝ)
  have h1 : 1 < L := (le_max_left _ _).trans_lt hlog
  have hlarge : 81 * C < L := (le_max_right _ _).trans_lt hlog
  have hpos : 0 < L := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hceil : ((⌈L⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have h := Nat.ceil_lt_add_one hpos.le
    push_cast
    linarith
  have hcol : (((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ) ≤ (3 * L) ^ 4 := by
    simpa only [Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 4
  change (r k N : ℝ) ≤ C * N / L ^ 5 at hb
  have hsmall : ((((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ) * r k N) < N := calc
    _ ≤ (3 * L) ^ 4 * (C * N / L ^ 5) :=
      mul_le_mul hcol hb (Nat.cast_nonneg _) (by positivity)
    _ = (81 * C / L) * N := by field_simp; ring
    _ < 1 * (N : ℝ) := mul_lt_mul_of_pos_right ((div_lt_one hpos).2 hlarge) hN'
    _ = _ := one_mul _
  intro c
  apply monochromatic_of_mul_lt (k := k) (by omega) _ c
  exact_mod_cast hsmall

end KoaOkano.Erdos142
