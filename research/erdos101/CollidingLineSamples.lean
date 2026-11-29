import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1

/-! A bound on choices that collide with the marks of an existing line sample. -/

namespace KoaOkano.CollidingLineSamples

open Finset EuclideanGeometry
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R3_H2_R1

/-- Marked intersections remove at most four pencils per selected line.
The factor three counts the three other points on each line of a pencil. -/
theorem collision_bound {V : Finset ℝ²} {A I : Finset (AffineSubspace ℝ ℝ²)}
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (sub : I ⊆ A) :
    3 * (A.filter (fun L => ∃ K ∈ I, ∃ p ∈ V, p ∈ K ∧ p ∈ L)).card ≤
      4 * I.card * (V.card - 1) := by
  classical
  let marks (K : AffineSubspace ℝ ℝ²) := V.filter (fun p => p ∈ K)
  let pts := I.biUnion marks
  let pencil (p : ℝ²) := A.filter (fun L => p ∈ L)
  have pts_bound : pts.card ≤ I.card * 4 :=
    card_biUnion_le_card_mul I marks 4 (fun K h => (four_points (rich K (sub h))).le)
  have pts_sub : pts ⊆ V := by
    intro p hp
    obtain ⟨K,_,h⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp h).1
  have hit_subset :
      A.filter (fun L => ∃ K ∈ I, ∃ p ∈ V, p ∈ K ∧ p ∈ L) ⊆ pts.biUnion pencil := by
    intro L h
    obtain ⟨ha,K,hk,p,hp,onK,onL⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨K,hk,mem_filter.mpr ⟨hp,onK⟩⟩,
      mem_filter.mpr ⟨ha,onL⟩⟩
  calc
    _ ≤ 3 * (pts.biUnion pencil).card := Nat.mul_le_mul_left 3 (card_le_card hit_subset)
    _ ≤ 3 * ∑ p ∈ pts, (pencil p).card := Nat.mul_le_mul_left 3 card_biUnion_le
    _ = ∑ p ∈ pts, 3 * (pencil p).card := mul_sum ..
    _ ≤ ∑ _p ∈ pts, (V.card - 1) := sum_le_sum (fun p hp => pencil_bound rich (pts_sub hp))
    _ = pts.card * (V.card - 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa [Nat.mul_comm] using pts_bound)

/-- If the collision budget is smaller than the family, at least one new
line avoids all marks on the seed. -/
theorem exists_extension {V : Finset ℝ²} {A I : Finset (AffineSubspace ℝ ℝ²)}
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (sub : I ⊆ A)
    (room : 4 * I.card * (V.card - 1) < 3 * A.card) :
    ∃ L ∈ A, ∀ K ∈ I, ∀ p ∈ V, p ∈ K → p ∉ L := by
  classical
  by_contra! none
  have covered : A ⊆ A.filter (fun L => ∃ K ∈ I, ∃ p ∈ V, p ∈ K ∧ p ∈ L) :=
    fun L hL => mem_filter.mpr ⟨hL, none L hL⟩
  have le := card_le_card covered
  have lt := (collision_bound rich sub).trans_lt room
  omega

end KoaOkano.CollidingLineSamples
