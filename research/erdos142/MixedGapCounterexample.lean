import Mathlib

/-!
# A finite counterexample to Conjecture 4.3 on mixed van der Waerden numbers

Maran, Reddy, Sharma and Tripathi, *Some results on a class of mixed van der Waerden
numbers*, Rocky Mountain Journal of Mathematics 48 (2018), pp. 885–904,
Conjecture 4.3 on p. 900. https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf

In a colouring that avoids a repeated colour among the first `r-1` colours, the
union of those colour classes contains at most `r-1` exceptional points. Conversely
any such set can be assigned distinct exceptional colours. The remaining colour
must contain a progression. We therefore compute the threshold on the actual
interval [1,N] by enumerating its possible exceptional sets.
-/

namespace KoaOkano.MixedVanDerWaerden

/-- Every choice of fewer than `r` exceptional points leaves a positive-step
`k`-term progression. All indices belong to the interval [1,N]. -/
def Forces (k r N : ℕ) : Prop :=
  ∀ H ∈ (Finset.Icc 1 N).powerset, H.card < r →
    ∃ a ∈ Finset.Icc 1 N, ∃ d ∈ Finset.Icc 1 N,
      ∀ i ∈ Finset.range k, a + i*d ≤ N ∧ a + i*d ∉ H

instance (k r N : ℕ) : Decidable (Forces k r N) := by unfold Forces; infer_instance

/-- The mixed van der Waerden number is the first forcing interval length. -/
noncomputable def w2 (k r : ℕ) : ℕ := sInf {N | Forces k r N}

private theorem forces_mono {k r n N : ℕ} (hn : n ≤ N) (h : Forces k r n) : Forces k r N := by
  intro H _ hcard
  let T := H.filter (fun x => x ∈ Finset.Icc 1 n)
  have ht : T ⊆ Finset.Icc 1 n := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  obtain ⟨a, ha, d, hd, hall⟩ := h T (Finset.mem_powerset.mpr ht)
    (lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ H)) hcard)
  have incl : Finset.Icc 1 n ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hn
  refine ⟨a, incl ha, d, incl hd, ?_⟩
  intro i hi
  obtain ⟨hupper, hmiss⟩ := hall i hi
  refine ⟨hupper.trans hn, fun hmem => hmiss (Finset.mem_filter.mpr ⟨hmem, ?_⟩)⟩
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1.trans (Nat.le_add_right _ _), hupper⟩

private theorem threshold {k r n : ℕ} (yes : Forces k r (n+1)) (no : ¬ Forces k r n) :
    w2 k r = n+1 := by
  exact (Nat.sInf_upward_closed_eq_succ_iff
    (s := {m : ℕ | Forces k r m}) (fun _ _ h => forces_mono h) n).mpr ⟨yes,no⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

theorem three_four : w2 3 4 = 8 :=
  threshold (n := 7) (by decide +kernel) (by decide +kernel)

theorem four_four : w2 4 4 = 12 :=
  threshold (n := 11) (by decide +kernel) (by decide +kernel)

theorem four_five : w2 4 5 = 14 :=
  threshold (n := 13) (by decide +kernel) (by decide +kernel)

/-- Both upper bounds in the published conjecture fail at the same interior pair. -/
theorem exact_gaps :
    (w2 4 4 : ℤ) - w2 3 4 = 4 ∧ (w2 4 5 : ℤ) - w2 3 4 = 6 := by
  rw [three_four, four_four, four_five]
  decide

/-- Conjecture 4.3 as printed, with signed differences and the largest prime ≤ k. -/
def conjecture43 : Prop :=
  ∀ k r : ℕ, 3 ≤ k → k ≤ r →
    let p := Nat.findGreatest Nat.Prime k
    ((p : ℤ) - 1 ≤ (w2 (k+1) r : ℤ) - w2 k r ∧ (w2 (k+1) r : ℤ) - w2 k r ≤ k) ∧
      ((p : ℤ) ≤ (w2 (k+1) (r+1) : ℤ) - w2 k r ∧ (w2 (k+1) (r+1) : ℤ) - w2 k r ≤ k)

theorem disproof : ¬ conjecture43 := by
  intro h
  have bad : (w2 4 4 : ℤ) - w2 3 4 ≤ 3 := (h 3 4 (by decide) (by decide)).1.2
  rw [exact_gaps.1] at bad
  omega

end KoaOkano.MixedVanDerWaerden
