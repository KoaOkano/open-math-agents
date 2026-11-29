import OMAStatements.S_oeis_a319317

/-!
# Comparing the exponents of three and four in factorials

Legendre connects the factorial valuations to binary and ternary digit sums. For t equal to the base-65536 logarithm rounded down, the exceptional indices have binary digit sum at least 9t or ternary digit sum at most 9t. Exact digit-generating polynomials bound the two proportions by decaying geometric sequences.

Source: https://oeis.org/A319317
-/

-- Credit: @KoaOkano

namespace A319317Density

open Finset OMA.S_oeis_a319317

abbrev ds (b k : ℕ) : ℕ := (Nat.digits b k).sum

theorem good_of_digits {k t : ℕ} (h₂ : ds 2 k < 9 * t)
    (h₃ : 9 * t < ds 3 k) : e3 k < e4 k := by
  have hbin := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := k)
  have hter := (show Nat.Prime 3 by decide).sub_one_mul_multiplicity_factorial (n := k)
  norm_num at hbin hter
  have hd2 := Nat.digit_sum_le 2 k
  have hd3 := Nat.digit_sum_le 3 k
  have fin := Nat.finiteMultiplicity_iff.mpr (show (4 : ℕ) ≠ 1 ∧ 0 < k.factorial from
    ⟨by decide, Nat.factorial_pos _⟩)
  unfold e3 e4
  change (Nat.digits 2 k).sum < _ at h₂
  change _ < (Nat.digits 3 k).sum at h₃
  apply fin.pow_dvd_iff_le_multiplicity.mp
  change 4 ^ (multiplicity 3 k.factorial + 1) ∣ k.factorial
  rw [show (4:ℕ) = 2 ^ 2 by decide, ←pow_mul]
  apply (Nat.finiteMultiplicity_iff.mpr
    (show (2:ℕ) ≠ 1 ∧ 0 < k.factorial from ⟨by decide, Nat.factorial_pos _⟩)).pow_dvd_iff_le_multiplicity.mpr
  omega

private theorem digit_block {b : ℕ} (hb : 1 < b) (j i : ℕ) (hi : i < b) :
    ds b (j*b+i) = ds b j + i := by
  by_cases h : i ≠ 0 ∨ j ≠ 0
  · rw [show j*b+i = i+b*j by ring, ds, Nat.digits_add b hb i j hi h]
    simp [ds, Nat.add_comm]
  · push_neg at h
    simp [h.1, h.2, ds]

private theorem block_sum {b : ℕ} (hb : 1 < b) (z : ℝ) (n : ℕ) :
    ∑ k ∈ range (n*b), z ^ ds b k =
      (∑ k ∈ range n, z ^ ds b k) * ∑ i ∈ range b, z ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, add_mul]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [digit_block hb n i (mem_range.mp hi), pow_add]

theorem weight_sum {b : ℕ} (hb : 1 < b) (z : ℝ) (l : ℕ) :
    ∑ k ∈ range (b ^ l), z ^ ds b k = (∑ i ∈ range b, z ^ i) ^ l := by
  induction l with
  | zero => simp [ds]
  | succ l ih => rw [pow_succ, block_sum hb, ih, pow_succ]

/-- Any group of exceptional indices whose individual weights are at least one
after scaling is bounded by the full digit-generating polynomial. -/
theorem card_weight {b l N : ℕ} (hb : 1 < b) (hN : N < b ^ l)
    (z c : ℝ) (hz : 0 ≤ z) (hc : 0 ≤ c) (s : Finset ℕ) (hs : s ⊆ Icc 1 N)
    (h : ∀ k ∈ s, 1 ≤ c * z ^ ds b k) :
    (s.card : ℝ) ≤ c * (∑ i ∈ range b, z ^ i) ^ l := by
  calc (s.card : ℝ) = ∑ _k ∈ s, (1:ℝ) := by simp
       _ ≤ ∑ k ∈ s, c * z ^ ds b k := sum_le_sum h
       _ ≤ ∑ k ∈ range (b ^ l), c * z ^ ds b k := by
         apply sum_le_sum_of_subset_of_nonneg
         · intro k hk
           exact mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp (hs hk)).2 hN)
         · intro k _ _
           positivity
       _ = c * (∑ i ∈ range b, z ^ i) ^ l := by rw [← mul_sum, weight_sum hb]

end A319317Density

namespace A319317Density

open Finset OMA.S_oeis_a319317

abbrev scale (N : ℕ) := Nat.log 65536 N
abbrev binaryTail (N : ℕ) := (Icc 1 N).filter (fun k => 9 * scale N ≤ ds 2 k)
abbrev ternaryTail (N : ℕ) := (Icc 1 N).filter (fun k => ds 3 k ≤ 9 * scale N)

noncomputable abbrev binaryDecay : ℝ := (7/3:ℝ)^16 / ((4/3:ℝ)^9 * 65536)
noncomputable abbrev ternaryDecay : ℝ := (37/48:ℝ)^10 / (3/4:ℝ)^9

theorem binary_bound (N : ℕ) (hN : 0 < N) :
    ((binaryTail N).card : ℝ) / N ≤ (7/3:ℝ)^16 * binaryDecay ^ scale N := by
  let t := scale N
  have hcap : N < 2 ^ (16 * (t + 1)) := by
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 65536) N
  have hweight := card_weight (b:=2) (by decide) hcap (4/3) (((4/3:ℝ)^(9*t))⁻¹)
    (by norm_num) (by positivity) (binaryTail N) (filter_subset ..) (by
      intro k hk
      have h := (mem_filter.mp hk).2
      have hpow : (4/3:ℝ) ^ (9*t) ≤ (4/3:ℝ) ^ ds 2 k :=
        pow_le_pow_right₀ (by norm_num) h
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      simpa using hpow)
  norm_num [sum_range_succ] at hweight
  have hbase : (65536:ℝ)^t ≤ N := by exact_mod_cast Nat.pow_log_le_self 65536 hN.ne'
  apply (div_le_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).2
  calc
    ((binaryTail N).card : ℝ) ≤ (((4/3:ℝ)^(9*t))⁻¹) * (7/3:ℝ)^(16*(t+1)) := hweight
    _ = ((7/3:ℝ)^16 * binaryDecay^t) * (65536:ℝ)^t := by
      simp only [binaryDecay, div_pow, mul_pow, pow_mul, pow_succ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)

theorem ternary_bound (N : ℕ) (hN : 0 < N) :
    ((ternaryTail N).card : ℝ) / N ≤ 3 * ternaryDecay ^ scale N := by
  let t := scale N
  let l := Nat.log 3 N + 1
  have hcap : N < 3 ^ l := Nat.lt_pow_succ_log_self (by decide) _
  have hweight := card_weight (b:=3) (by decide) hcap (3/4) (((3/4:ℝ)^(9*t))⁻¹)
    (by norm_num) (by positivity) (ternaryTail N) (filter_subset ..) (by
      intro k hk
      have h := (mem_filter.mp hk).2
      have hpow : (3/4:ℝ) ^ (9*t) ≤ (3/4:ℝ) ^ ds 3 k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      simpa using hpow)
  norm_num [sum_range_succ] at hweight
  have hbase : (3:ℝ)^l ≤ 3*(N:ℝ) := by
    change (3:ℝ)^(Nat.log 3 N + 1) ≤ _
    rw [pow_succ]
    have h : (3:ℝ)^(Nat.log 3 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 3 hN.ne'
    linarith
  have hlen : 10*t ≤ l := by
    have hn : (3:ℕ)^(10*t) ≤ N := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (by decide : (3:ℕ)^10 ≤ 65536) t).trans
        (Nat.pow_log_le_self 65536 hN.ne')
    exact (Nat.le_log_of_pow_le (by decide) hn).trans (Nat.le_succ _)
  have hpower : (37/48:ℝ)^l ≤ (37/48:ℝ)^(10*t) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
  apply (div_le_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).2
  calc
    ((ternaryTail N).card : ℝ) ≤ (((3/4:ℝ)^(9*t))⁻¹) * (37/16:ℝ)^l := hweight
    _ = (((3/4:ℝ)^(9*t))⁻¹) * ((37/48:ℝ)^l * (3:ℝ)^l) := by
      rw [←mul_pow]; norm_num
    _ ≤ (((3/4:ℝ)^(9*t))⁻¹) * ((37/48:ℝ)^(10*t) * (3*N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hpower hbase (by positivity) (by positivity)
    _ = _ := by simp only [ternaryDecay, pow_mul, div_pow]; ring

end A319317Density

namespace A319317Density

open Finset Filter OMA.S_oeis_a319317
open scoped Topology

noncomputable abbrev freq (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  (((Icc 1 N).filter P).card : ℝ) / N

theorem rare (P : ℕ → Prop) [DecidablePred P] (hp : ∀ k, P k → ¬ e3 k < e4 k) :
    Tendsto (freq P) atTop (𝓝 0) := by
  have hscale : Tendsto scale atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [eventually_ge_atTop ((65536:ℕ)^t)] with N hN
    exact Nat.le_log_of_pow_le (by decide : 1 < 65536) hN
  have hdecay (z : ℝ) (hz : 0 ≤ z) (hz' : z < 1) :
      Tendsto (fun N => z ^ scale N) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hz hz').comp hscale
  have h₂ := (hdecay binaryDecay (by norm_num [binaryDecay]) (by norm_num [binaryDecay])).const_mul ((7/3:ℝ)^16)
  have h₃ := (hdecay ternaryDecay (by norm_num [ternaryDecay]) (by norm_num [ternaryDecay])).const_mul 3
  apply squeeze_zero' (Eventually.of_forall fun N => by unfold freq; positivity) _
    (show Tendsto (fun N => (7/3:ℝ)^16 * binaryDecay^scale N + 3 * ternaryDecay^scale N) atTop (𝓝 0) by
      simpa using h₂.add h₃)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hs : (Icc 1 N).filter P ⊆ binaryTail N ∪ ternaryTail N := by
    intro k hk
    obtain ⟨hr, hk⟩ := mem_filter.mp hk
    by_cases h : 9 * scale N ≤ ds 2 k
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
    · apply mem_union_right _ (mem_filter.mpr ⟨hr, ?_⟩)
      exact le_of_not_gt (fun h₃ => hp k hk (good_of_digits (lt_of_not_ge h) h₃))
  have hcard : (((Icc 1 N).filter P).card : ℝ) ≤
      ((binaryTail N).card : ℝ) + (ternaryTail N).card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le ..)
  calc freq P N ≤ ((binaryTail N).card : ℝ)/N + ((ternaryTail N).card : ℝ)/N := by
          rw [←add_div]; exact div_le_div_of_nonneg_right hcard (by positivity)
       _ ≤ _ := add_le_add (binary_bound N hN) (ternary_bound N hN)

theorem typical : Tendsto (freq (fun k => e3 k < e4 k)) atTop (𝓝 1) := by
  let P := fun k => e3 k < e4 k
  have hz := rare (fun k => ¬ P k) (fun _ h => h)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  apply (show Tendsto (fun N => 1 - freq (fun k => ¬ P k) N) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hcard : ((Icc 1 N).filter P).card + ((Icc 1 N).filter (fun k => ¬ P k)).card = N := by
    simpa using (Icc 1 N).card_filter_add_card_filter_not P
  have hreal : (((Icc 1 N).filter P).card : ℝ) +
      (((Icc 1 N).filter (fun k => ¬ P k)).card : ℝ) = N := by exact_mod_cast hcard
  change 1 - _ / (N:ℝ) = _ / (N:ℝ)
  field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0)]
  linarith

end A319317Density

open A319317Density OMA.S_oeis_a319317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a319317.main := by
  refine ⟨typical, rare _ (fun k h => ?_), rare _ (fun k h => ?_)⟩
  · exact not_lt_of_ge h.le
  · omega
