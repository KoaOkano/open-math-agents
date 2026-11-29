import OMAReductions.R_OeisA160324_conjecture3_R1

/-!
# Finite representation counts in A160324

For each of the hundred values in the finite step of @eltociear's
reduction, we give an index and compute its representation count. After
fixing the pentagonal and hexagonal summands, at most one square can
complete the representation.
-/

-- Credit: @KoaOkano
namespace A160324Certificate
open OeisA160324

private def hit (n c : ℕ) : ℕ :=
  if c ≤ n ∧ (n-c).sqrt ^ 2 = n-c then 1 else 0

private theorem square_sum (n c : ℕ) :
    (∑ x ∈ Finset.range (n.sqrt+2), if x^2+c=n then 1 else 0) = hit n c := by
  unfold hit
  have root_eq {x : ℕ} (hx : x^2+c=n) : x = (n-c).sqrt := by
    have he : n-c=x^2 := by omega
    rw [he, Nat.sqrt_eq']
  split
  next h =>
    have hm : (n-c).sqrt ∈ Finset.range (n.sqrt+2) := by
      have hl := Nat.sqrt_le_sqrt (Nat.sub_le n c)
      simp only [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single_of_mem _ hm]
    · have he := h.2
      have hc := h.1
      simp [show (n-c).sqrt ^ 2 + c = n by omega]
    · intro x _ hne
      exact if_neg (fun hx => hne (root_eq hx))
  next h =>
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    intro hx
    have he := root_eq hx
    exact h ⟨by omega, by rw [← he]; omega⟩

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumRange f k + f k

private theorem sumRange_eq (f : ℕ → ℕ) (k : ℕ) :
    sumRange f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange, ih, Finset.sum_range_succ]

private def fast (n : ℕ) : ℕ :=
  sumRange (fun y => sumRange (fun z => hit n (OeisA160324.pentagonal y + hexagonal z))
    (n.sqrt+2)) (n.sqrt+2)

private theorem fast_eq (n : ℕ) : a n = fast n := by
  unfold a fast
  simp only [sumRange_eq]
  let R := Finset.range (n.sqrt+2)
  change (∑ x ∈ R, ∑ y ∈ R, ∑ z ∈ R,
      if x^2 + OeisA160324.pentagonal y + hexagonal z=n then 1 else 0) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simpa only [Nat.add_assoc] using square_sum n (OeisA160324.pentagonal y + hexagonal z)

private theorem witness (n k : ℕ) (hn : n ≤ 20000) (hc : fast n = k) :
    ∃ m : ℕ, m ≤ 20000 ∧ OeisA160324.a m = k :=
  ⟨n, hn, (fast_eq n).trans hc⟩

end A160324Certificate

open A160324Certificate in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA160324_conjecture3_R1.H1 := by
  intro k hk hK
  interval_cases k
  · exact witness 0 1 (by decide) (by decide +kernel)
  · exact witness 9 2 (by decide) (by decide +kernel)
  · exact witness 1 3 (by decide) (by decide +kernel)
  · exact witness 6 4 (by decide) (by decide +kernel)
  · exact witness 16 5 (by decide) (by decide +kernel)
  · exact witness 36 6 (by decide) (by decide +kernel)
  · exact witness 50 7 (by decide) (by decide +kernel)
  · exact witness 37 8 (by decide) (by decide +kernel)
  · exact witness 66 9 (by decide) (by decide +kernel)
  · exact witness 82 10 (by decide) (by decide +kernel)
  · exact witness 167 11 (by decide) (by decide +kernel)
  · exact witness 121 12 (by decide) (by decide +kernel)
  · exact witness 162 13 (by decide) (by decide +kernel)
  · exact witness 236 14 (by decide) (by decide +kernel)
  · exact witness 226 15 (by decide) (by decide +kernel)
  · exact witness 276 16 (by decide) (by decide +kernel)
  · exact witness 302 17 (by decide) (by decide +kernel)
  · exact witness 446 18 (by decide) (by decide +kernel)
  · exact witness 478 19 (by decide) (by decide +kernel)
  · exact witness 532 20 (by decide) (by decide +kernel)
  · exact witness 457 21 (by decide) (by decide +kernel)
  · exact witness 586 22 (by decide) (by decide +kernel)
  · exact witness 677 23 (by decide) (by decide +kernel)
  · exact witness 521 24 (by decide) (by decide +kernel)
  · exact witness 666 25 (by decide) (by decide +kernel)
  · exact witness 852 26 (by decide) (by decide +kernel)
  · exact witness 976 27 (by decide) (by decide +kernel)
  · exact witness 877 28 (by decide) (by decide +kernel)
  · exact witness 1006 29 (by decide) (by decide +kernel)
  · exact witness 1046 30 (by decide) (by decide +kernel)
  · exact witness 1277 31 (by decide) (by decide +kernel)
  · exact witness 1381 32 (by decide) (by decide +kernel)
  · exact witness 1857 33 (by decide) (by decide +kernel)
  · exact witness 1556 34 (by decide) (by decide +kernel)
  · exact witness 1507 35 (by decide) (by decide +kernel)
  · exact witness 1657 36 (by decide) (by decide +kernel)
  · exact witness 1832 37 (by decide) (by decide +kernel)
  · exact witness 1732 38 (by decide) (by decide +kernel)
  · exact witness 2336 39 (by decide) (by decide +kernel)
  · exact witness 2299 40 (by decide) (by decide +kernel)
  · exact witness 2007 41 (by decide) (by decide +kernel)
  · exact witness 2677 42 (by decide) (by decide +kernel)
  · exact witness 2326 43 (by decide) (by decide +kernel)
  · exact witness 2117 44 (by decide) (by decide +kernel)
  · exact witness 2591 45 (by decide) (by decide +kernel)
  · exact witness 2502 46 (by decide) (by decide +kernel)
  · exact witness 2516 47 (by decide) (by decide +kernel)
  · exact witness 2592 48 (by decide) (by decide +kernel)
  · exact witness 3106 49 (by decide) (by decide +kernel)
  · exact witness 3557 50 (by decide) (by decide +kernel)
  · exact witness 3152 51 (by decide) (by decide +kernel)
  · exact witness 3971 52 (by decide) (by decide +kernel)
  · exact witness 3652 53 (by decide) (by decide +kernel)
  · exact witness 4301 54 (by decide) (by decide +kernel)
  · exact witness 3421 55 (by decide) (by decide +kernel)
  · exact witness 4527 56 (by decide) (by decide +kernel)
  · exact witness 3547 57 (by decide) (by decide +kernel)
  · exact witness 4917 58 (by decide) (by decide +kernel)
  · exact witness 4686 59 (by decide) (by decide +kernel)
  · exact witness 4111 60 (by decide) (by decide +kernel)
  · exact witness 4587 61 (by decide) (by decide +kernel)
  · exact witness 4496 62 (by decide) (by decide +kernel)
  · exact witness 5427 63 (by decide) (by decide +kernel)
  · exact witness 5461 64 (by decide) (by decide +kernel)
  · exact witness 6407 65 (by decide) (by decide +kernel)
  · exact witness 5329 66 (by decide) (by decide +kernel)
  · exact witness 6571 67 (by decide) (by decide +kernel)
  · exact witness 6956 68 (by decide) (by decide +kernel)
  · exact witness 5966 69 (by decide) (by decide +kernel)
  · exact witness 6802 70 (by decide) (by decide +kernel)
  · exact witness 6037 71 (by decide) (by decide +kernel)
  · exact witness 7166 72 (by decide) (by decide +kernel)
  · exact witness 7012 73 (by decide) (by decide +kernel)
  · exact witness 6841 74 (by decide) (by decide +kernel)
  · exact witness 8342 75 (by decide) (by decide +kernel)
  · exact witness 6641 76 (by decide) (by decide +kernel)
  · exact witness 7607 77 (by decide) (by decide +kernel)
  · exact witness 8816 78 (by decide) (by decide +kernel)
  · exact witness 8507 79 (by decide) (by decide +kernel)
  · exact witness 9812 80 (by decide) (by decide +kernel)
  · exact witness 8321 81 (by decide) (by decide +kernel)
  · exact witness 8332 82 (by decide) (by decide +kernel)
  · exact witness 10377 83 (by decide) (by decide +kernel)
  · exact witness 9697 84 (by decide) (by decide +kernel)
  · exact witness 10736 85 (by decide) (by decide +kernel)
  · exact witness 10412 86 (by decide) (by decide +kernel)
  · exact witness 9376 87 (by decide) (by decide +kernel)
  · exact witness 10041 88 (by decide) (by decide +kernel)
  · exact witness 10362 89 (by decide) (by decide +kernel)
  · exact witness 10687 90 (by decide) (by decide +kernel)
  · exact witness 12056 91 (by decide) (by decide +kernel)
  · exact witness 10271 92 (by decide) (by decide +kernel)
  · exact witness 9922 93 (by decide) (by decide +kernel)
  · exact witness 9816 94 (by decide) (by decide +kernel)
  · exact witness 12427 95 (by decide) (by decide +kernel)
  · exact witness 12512 96 (by decide) (by decide +kernel)
  · exact witness 12771 97 (by decide) (by decide +kernel)
  · exact witness 10986 98 (by decide) (by decide +kernel)
  · exact witness 11737 99 (by decide) (by decide +kernel)
  · exact witness 14696 100 (by decide) (by decide +kernel)
