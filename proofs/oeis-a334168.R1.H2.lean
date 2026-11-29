import OMAReductions.R_oeis_a334168_R1

/-! The rational separation method for the finite range was suggested in the reduction by @Mapika. The bounds here use a Taylor series and an explicit coprime approximation to log 10. -/

namespace DecimalRootGap
open Finset

private def low : ℚ := 217994583277 / 94673844602
private def high : ℚ := low + 1/10^21
private def series : ℚ := 2 * ∑ i ∈ range 170, (9/11 : ℚ)^(2*i+1)/(2*i+1)
private def error : ℚ := 2*(9/11 : ℚ)^341/(1-(9/11:ℚ)^2)

private theorem enclosure : (low : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (high : ℝ) := by
  have h := Real.sum_range_le_log_div (x:=(9/11:ℝ)) (by norm_num) (by norm_num) 170
  have h' := Real.log_div_le_sum_range_add (x:=(9/11:ℝ)) (by norm_num) (by norm_num) 170
  rw [show ((1+9/11)/(1-9/11):ℝ) = 10 by norm_num] at h h'
  rw [show 2*170+1 = 341 by decide] at h'
  have h₁ : low ≤ series := by decide +kernel
  have h₂ : series + error ≤ high := by decide +kernel
  have h₃ : (series : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (series:ℝ)+(error:ℝ) := by
    dsimp [series,error]
    push_cast
    rw [mul_div_assoc (2:ℝ) ((9/11:ℝ)^341)]
    constructor <;> linarith
  constructor
  · exact (by exact_mod_cast h₁ : (low:ℝ) ≤ (series:ℝ)).trans h₃.1
  · exact h₃.2.trans (by exact_mod_cast h₂)

private def nearestBelow (n : ℕ) := n*217994583277 / 94673844602

private theorem small_checks : ∀ i : Fin 35, 2 ≤ i.val →
    ((nearestBelow i.val : ℚ) + 9*i.val^2/(10:ℚ)^i.val < i.val*low ∧
      i.val*high + 9*i.val^2/(10:ℚ)^i.val < (nearestBelow i.val : ℚ)+1) := by
  decide +kernel

private theorem small {n : ℕ} (hn : 2 ≤ n) (hn' : n < 35) (j : ℤ) :
    9*(n:ℝ)^2/10^n < |(n:ℝ)*Real.log 10 - (j:ℝ)| := by
  have hc := small_checks ⟨n, hn'⟩ hn
  change ((nearestBelow n : ℚ) + 9*(n:ℚ)^2/10^n < n*low ∧
    n*high + 9*(n:ℚ)^2/10^n < (nearestBelow n : ℚ)+1) at hc
  have ha : (nearestBelow n : ℝ) + 9*(n:ℝ)^2/10^n < n*(low:ℝ) := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr hc.1
    push_cast at h
    exact h
  have hb : (n:ℝ)*(high:ℝ) + 9*(n:ℝ)^2/10^n < (nearestBelow n : ℝ)+1 := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr hc.2
    push_cast at h
    exact h
  have hl := mul_le_mul_of_nonneg_left enclosure.1 (Nat.cast_nonneg (α:=ℝ) n)
  have hu := mul_le_mul_of_nonneg_left enclosure.2 (Nat.cast_nonneg (α:=ℝ) n)
  rcases le_or_gt j (nearestBelow n : ℤ) with hj | hj
  · have hj' : (j:ℝ) ≤ nearestBelow n := by exact_mod_cast hj
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have hj' : (nearestBelow n : ℝ)+1 ≤ j := by exact_mod_cast (show (nearestBelow n : ℤ)+1 ≤ j by omega)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

set_option maxHeartbeats 800000 in
theorem finite_gap {n : ℕ} (hn : 2 ≤ n) (hN : n < 10^9) (j : ℤ) :
    9*(n:ℝ)^2/10^n < |(n:ℝ)*Real.log 10 - (j:ℝ)| := by
  by_cases hs : n < 35
  · exact small hn hs j
  have hni : 0 < (n:ℤ) := by omega
  have hNi : (n:ℤ) < 1000000000 := by exact_mod_cast hN
  have hd : (n:ℤ)*217994583277 - j*94673844602 ≠ 0 := by
    intro hz
    have hmul : (n:ℤ) = 94673844602*(j*37714553219-n*86840968031) := by
      linear_combination 37714553219 * hz
    generalize j*37714553219-(n:ℤ)*86840968031 = z at hmul
    rcases le_or_gt z 0 with hz0 | hz0
    · linarith only [hmul,hz0,hni]
    · have hz1 : 1 ≤ z := hz0
      linarith only [hmul,hz1,hNi]
  have hnR : (n:ℝ) < 1000000000 := by exact_mod_cast hN
  have hpow : (10:ℝ)^35 ≤ 10^n := pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt hs)
  have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have tiny : 9*(n:ℝ)^2/10^n < 1/200000000000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos (sub_pos.mpr hnR) (show 0 < (1000000000:ℝ)+n by positivity)]
  have hl := mul_le_mul_of_nonneg_left enclosure.1 hnn
  have hu := mul_le_mul_of_nonneg_left enclosure.2 hnn
  norm_num [low,high] at hl hu
  rcases lt_or_gt_of_ne hd with h | h
  · have h' : (n:ℝ)*217994583277 - (j:ℝ)*94673844602 ≤ -1 := by
      exact_mod_cast (show (n:ℤ)*217994583277-j*94673844602 ≤ -1 by omega)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have h' : 1 ≤ (n:ℝ)*217994583277 - (j:ℝ)*94673844602 := by
      exact_mod_cast (show 1 ≤ (n:ℤ)*217994583277-j*94673844602 by omega)
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end DecimalRootGap


theorem OMA.solution : OMA.R_oeis_a334168_R1.H2 := fun _ hn hN j => DecimalRootGap.finite_gap hn hN j
