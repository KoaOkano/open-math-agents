import OMAStatements.S_oeis_a091892

/-!
Kurkov's threshold holds at 331775. Its successor is 81 times 2^12 and
81 has binary expansion 1010001, so four zero bits remain after removing
the twelve trailing zeros. The threshold inequality is an equality.

The number 331775 and each of the nine parts below have fourteen set
bits. The singleton partition and the nine-part partition disprove
the proposed characterization.
-/

namespace BinaryPartitionCounterexample

open OMA.S_oeis_a091892

private def parts : List ℕ :=
  [30719, 31743, 32255, 32511, 32639, 32703, 32735, 49135, 57335]

private theorem check_parts : ∀ j ∈ parts, 0 < j ∧ weight j = weight 331775 := by
  decide +kernel

private def many : Nat.Partition 331775 where
  parts := (parts : Multiset ℕ)
  parts_pos := by
    intro j hj
    exact (check_parts j hj).1
  parts_sum := by decide +kernel

private def single : Nat.Partition 331775 where
  parts := {331775}
  parts_pos := by
    intro j hj
    have h : j = 331775 := Multiset.mem_singleton.mp hj
    omega
  parts_sum := by simp

private theorem not_member : ¬ member 331775 := by
  rintro ⟨p, _, unique⟩
  have h₁ : single = p := unique single (by
    intro j hj
    have h : j = 331775 := Multiset.mem_singleton.mp hj
    rw [h])
  have h₂ : many = p := unique many (fun j hj => (check_parts j hj).2)
  have hc := congrArg (fun q : Nat.Partition 331775 => q.parts.card) (h₁.trans h₂.symm)
  change 1 = 9 at hc
  omega

theorem result : ¬ (type_of% @OMA.S_oeis_a091892.main) := by
  intro h
  have criterion : threshold 331775 := by
    unfold threshold
    decide +kernel
  exact not_member ((h.2 331775 (by decide)).2 criterion)

end BinaryPartitionCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091892.main) :=
  BinaryPartitionCounterexample.result
