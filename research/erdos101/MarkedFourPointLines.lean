import OMAReductions.R_Erdos101_erdos_101_R1
import MarkedIncidences

/-!
A consequence for the four-point line relation in Erdős 101. All selected
anchors lie in the marked set T. Their common neighbours lie in the ambient
set S. The two sets play different roles in the size estimates.
-/

namespace KoaOkano.MarkedFourPointLines

open EuclideanGeometry MvPolynomial Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1

def adjacent (S : Finset ℝ²) (p q : ℝ²) : Prop :=
  p ≠ q ∧ line[ℝ,p,q] ∈ linesWithPointsFor 4 (S : Set ℝ²)

/-- Each four-point line through a marked point supplies three distinct
    neighbours, and different lines through that point supply disjoint triples. -/
theorem neighbors_in_pencil {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (ha : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    3*A.card ≤ (S.filter (adjacent S p)).card := by
  classical
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have dis : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM neq
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hne,h⟩ := mem_erase.mp hqL
    have m := (mem_erase.mp hqM).2
    exact neq ((line_through (ha L hL).2 (ha L hL).1 (mem_filter.mp h).2 hne.symm).symm.trans
      (line_through (ha M hM).2 (ha M hM).1 (mem_filter.mp m).2 hne.symm))
  have num (L) (hL : L ∈ A) : (others L).card = 3 := by
    dsimp [others]
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp,(ha L hL).1⟩),four_points (ha L hL).2]
  have sub : A.biUnion others ⊆ S.filter (adjacent S p) := by
    intro q hq
    obtain ⟨L,hL,hq'⟩ := mem_biUnion.mp hq
    obtain ⟨hne,h⟩ := mem_erase.mp hq'
    obtain ⟨hs,hm⟩ := mem_filter.mp h
    obtain ⟨hpL,hfour⟩ := ha L hL
    exact mem_filter.mpr ⟨hs,hne.symm,(line_through hfour hpL hm hne.symm).symm ▸ hfour⟩
  have total := card_le_card sub
  rw [card_biUnion dis,Finset.sum_congr rfl (fun L hL => num L hL)] at total
  simpa [Nat.mul_comm] using total

/-- A curve or a determining marked sample with many common four-point neighbours.
    Degree d is chosen before looking at the configuration. -/
theorem marked_curve_or_anchors (S T : Finset ℝ²) (k d : ℕ)
    (hT : T.Nonempty) (hS : S.Nonempty) (sub : T ⊆ S)
    (rich : ∀ a ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), S.card ≤ k*A.card ∧
      ∀ L ∈ A, a ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      T.card < 4*k*(T.filter fun a => eval (fun i => a i) F = 0).card) ∨
    (∃ as : List ℝ², as.length = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
      (∀ a ∈ as, a ∈ T) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ a ∈ as, eval (fun i => a i) F = 0) → F = 0) ∧
      ∃ W ⊆ S, S.card ≤ (2*k)*(4*k)^as.length * W.card ∧
        ∀ a ∈ as, ∀ w ∈ W, adjacent S a w) := by
  apply KoaOkano.MarkedIncidences.curve_or_determining (adjacent S) (fun a i => a i) T S k d hT hS
  intro a ha
  obtain ⟨A,quota,lines⟩ := rich a ha
  have count := neighbors_in_pencil (sub ha) A lines
  exact quota.trans (Nat.mul_le_mul_left k (by omega))

end KoaOkano.MarkedFourPointLines
