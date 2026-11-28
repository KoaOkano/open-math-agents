import ShadowUnions

/-! Cardinalities and avoidance for the concrete family of unordered affine triples. -/

namespace KoaOkano.ShadowPacking

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def entries {r : ℕ} {V : Type*} [DecidableEq V] (f : Fin r → V) : Finset V :=
  Finset.univ.image f

private theorem entries_mem {r : ℕ} {V : Type*} [DecidableEq V] {x : V} {f : Fin r → V} :
    x ∈ entries f ↔ ∃ i, f i=x := by classical simp [entries]

private theorem entries_injective {r : ℕ} {f g : Fin r → Fin 12 × K}
    (hf : StrictMono fun i => (f i).1) (hg : StrictMono fun i => (g i).1)
    (eqn : entries f=entries g) : f=g := by
  classical
  have ranges : Set.range f=Set.range g := by
    ext x
    change (∃ i, f i=x) ↔ ∃ i, g i=x
    rw [← entries_mem,← entries_mem,eqn]
  have project := congrArg (fun S : Set (Fin 12 × K) => Prod.fst '' S) ranges
  have coords : (fun i => (f i).1) = fun i => (g i).1 :=
    (hf.range_inj hg).mp (by
      change Set.range (Prod.fst ∘ f) = Set.range (Prod.fst ∘ g)
      rw [Set.range_comp,Set.range_comp]
      exact project)
  funext i
  have h : f i ∈ Set.range g := ranges ▸ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := h
  have ix : i=j := hg.injective ((congrFun coords i).symm.trans
    (congrArg Prod.fst hj).symm)
  simpa [ix] using hj.symm

private theorem entries_count {r : ℕ} {f : Fin r → Fin 12 × K}
    (hf : StrictMono fun i => (f i).1) : (entries f).card=r := by
  classical
  have inj : Function.Injective f := fun i j eqn => hf.injective (congrArg Prod.fst eqn)
  unfold entries
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

private theorem lifts_mem {r : ℕ} (coord : Fin 12 ↪ K) (F : Finset (Fin r → Fin 12))
    (w : Fin r → Fin 12 × K) :
    w ∈ liftedTuples coord F ↔ ∃ f ∈ F, ∃ s t : K, liftTuple coord f (s,t)=w := by
  classical
  simp [liftedTuples,Finset.mem_image,Prod.exists]

private theorem edge_mono {f : Fin 3 → Fin 12} (hf : f ∈ seedEdges) : StrictMono f := by
  obtain ⟨h₁,h₂,_⟩ := (Finset.mem_filter.mp hf).2
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> assumption

private theorem pair_mono {f : Fin 2 → Fin 12} (hf : f ∈ seedPairs) : StrictMono f := by
  have h := (Finset.mem_filter.mp hf).2.1
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  exact h

private theorem permutations :
    ∀ f ∈ seedEdges, ∀ i j k : Fin 3, i≠j → i≠k → j≠k →
      seed (f i) (f j) (f k)=true := by decide +kernel

private theorem subpairs :
    ∀ f ∈ seedEdges, ∀ i j : Fin 3, i<j → ![f i,f j] ∈ seedPairs := by decide +kernel

private theorem extend_pairs :
    ∀ g ∈ seedPairs, ∃ f ∈ seedEdges, ∃ i j : Fin 3, f i=g 0 ∧ f j=g 1 := by decide +kernel

noncomputable def affineFamily (coord : Fin 12 ↪ K) : Finset (Finset (Fin 12 × K)) := by
  classical
  exact (liftedTuples coord seedEdges).image entries

private noncomputable def affinePairs (coord : Fin 12 ↪ K) : Finset (Finset (Fin 12 × K)) := by
  classical
  exact (liftedTuples coord seedPairs).image entries

private theorem lifted_mono {r : ℕ} {F : Finset (Fin r → Fin 12)}
    (ordered : ∀ f ∈ F, StrictMono f) {coord : Fin 12 ↪ K}
    {w : Fin r → Fin 12 × K} (hw : w ∈ liftedTuples coord F) : StrictMono fun i => (w i).1 := by
  obtain ⟨f,hf,s,t,rfl⟩ := (lifts_mem coord F w).mp hw
  exact ordered f hf

theorem affine_family_counts (coord : Fin 12 ↪ K) :
    (affineFamily coord).card = 31*Fintype.card K^2 ∧ (affinePairs coord).card = 30*Fintype.card K^2 := by
  classical
  constructor
  · unfold affineFamily
    rw [Finset.card_image_of_injOn]
    · exact (affine_seed_counts coord).1
    · exact fun f hf g hg eqn => entries_injective (lifted_mono (fun _ => edge_mono) hf)
        (lifted_mono (fun _ => edge_mono) hg) eqn
  · unfold affinePairs
    rw [Finset.card_image_of_injOn]
    · exact (affine_seed_counts coord).2
    · exact fun f hf g hg eqn => entries_injective (lifted_mono (fun _ => pair_mono) hf)
        (lifted_mono (fun _ => pair_mono) hg) eqn

theorem uniform_family (coord : Fin 12 ↪ K) (E : Finset (Fin 12 × K)) (he : E∈affineFamily coord) :
    E.card=3 := by
  classical
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
  exact entries_count (lifted_mono (fun _ => edge_mono) hw)

private theorem member_affine (coord : Fin 12 ↪ K) (X A B : Fin 12 × K)
    (mem : {X,A,B} ∈ affineFamily coord) :
    AffineTriple coord (fun x a b => seed x a b=true) X A B := by
  classical
  have cnt := uniform_family coord {X,A,B} mem
  obtain ⟨w,hw,equal⟩ := Finset.mem_image.mp mem
  obtain ⟨f,hf,s,t,rfl⟩ := (lifts_mem coord seedEdges w).mp hw
  let lifted := liftTuple coord f (s,t)
  have xx : X ∈ entries lifted := by rw [equal]; simp
  have aa : A ∈ entries lifted := by rw [equal]; simp
  have bb : B ∈ entries lifted := by rw [equal]; simp
  obtain ⟨i,rfl⟩ := entries_mem.mp xx
  obtain ⟨j,rfl⟩ := entries_mem.mp aa
  obtain ⟨k,rfl⟩ := entries_mem.mp bb
  have neq (x y : Fin 12 × K) : ({x,y} : Finset _).card ≤ 2 :=
    (Finset.card_insert_le x {y}).trans (by simp)
  have ij : i≠j := by rintro rfl; simp only [Finset.insert_idem] at cnt; have := neq (lifted i) (lifted k); omega
  have ik : i≠k := by
    rintro rfl
    have he : ({lifted i,lifted j,lifted i} : Finset _) = {lifted i,lifted j} := by
      ext z; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [he] at cnt
    have := neq (lifted i) (lifted j)
    omega
  have jk : j≠k := by
    rintro rfl
    have he : ({lifted i,lifted j,lifted j} : Finset _) = {lifted i,lifted j} := by
      ext z; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [he] at cnt
    have := neq (lifted i) (lifted j)
    omega
  exact ⟨permutations f hf i j k ij ik jk,s,t,rfl,rfl,rfl⟩

theorem affine_unique_unions (coord : Fin 12 ↪ K) : ¬(affineFamily coord).HasRepeatedDisjointUnion := by
  apply no_repeated_unions _ (uniform_family coord)
  intro x y xy a b xa ya c d xc yc
  exact affine_preserves coord _ seed_proper seed_intersecting x y xy a b
    (member_affine coord _ _ _ xa) (member_affine coord _ _ _ ya) c d
    (member_affine coord _ _ _ xc) (member_affine coord _ _ _ yc)

/-- The actual two-shadow used by the site's Hall inequality. -/
noncomputable def pairShadow (H : Finset (Finset (Fin 12 × K))) : Finset (Finset (Fin 12 × K)) := by
  classical
  exact ((Finset.univ : Finset (Fin 12 × K)).powersetCard 2).filter fun p => ∃ e ∈ H,p⊆e

private theorem entries_two (h : Fin 2 → Fin 12 × K) : entries h = {h 0,h 1} := by
  classical
  ext z
  rw [entries_mem]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem shadow_eq_affine_pairs (coord : Fin 12 ↪ K) :
    pairShadow (affineFamily coord) = affinePairs coord := by
  classical
  ext P
  constructor
  · intro hp
    obtain ⟨pc,E,hE,sub⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,card⟩ := Finset.mem_powersetCard.mp pc
    obtain ⟨X,Y,xy,rfl⟩ := Finset.card_eq_two.mp card
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨f,hf,s,t,rfl⟩ := (lifts_mem coord seedEdges w).mp hw
    obtain ⟨i,rfl⟩ := entries_mem.mp (sub (by simp : X ∈ ({X,Y} : Finset _)))
    obtain ⟨j,rfl⟩ := entries_mem.mp (sub (by simp : Y ∈ ({_,Y} : Finset _)))
    have make (i j : Fin 3) (hij : i<j) :
        ({liftTuple coord f (s,t) i,liftTuple coord f (s,t) j} : Finset _) ∈ affinePairs coord := by
      let g : Fin 2 → Fin 12 := ![f i,f j]
      have hg : g∈seedPairs := subpairs f hf i j hij
      have lifted := (lifts_mem coord seedPairs (liftTuple coord g (s,t))).mpr ⟨g,hg,s,t,rfl⟩
      apply Finset.mem_image.mpr ⟨_,lifted,?_⟩
      rw [entries_two]
      rfl
    rcases lt_trichotomy i j with h|h|h
    · exact make i j h
    · subst j
      exact (xy rfl).elim
    · simpa [Finset.pair_comm] using make j i h
  · intro hp
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨g,hg,s,t,rfl⟩ := (lifts_mem coord seedPairs w).mp hw
    obtain ⟨f,hf,i,j,hi,hj⟩ := extend_pairs g hg
    have lifted := (lifts_mem coord seedEdges (liftTuple coord f (s,t))).mpr ⟨f,hf,s,t,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,entries_count (pair_mono hg)⟩,
      _,Finset.mem_image.mpr ⟨_,lifted,rfl⟩,?_⟩
    intro z hz
    obtain ⟨k,rfl⟩ := entries_mem.mp hz
    apply entries_mem.mpr
    fin_cases k
    · exact ⟨i,by simp [liftTuple,hi]⟩
    · exact ⟨j,by simp [liftTuple,hj]⟩

/-- A family on 12 times the field size with 31 times its square in edges,
30 times its square in shadow pairs, and no repeated disjoint union. -/
theorem quadratic_shadow_defect (coord : Fin 12 ↪ K) :
    ∃ H : Finset (Finset (Fin 12 × K)), (∀ e∈H,e.card=3) ∧ ¬H.HasRepeatedDisjointUnion ∧
      H.card=31*Fintype.card K^2 ∧ (pairShadow H).card=30*Fintype.card K^2 := by
  refine ⟨affineFamily coord,uniform_family coord,affine_unique_unions coord,
    (affine_family_counts coord).1,?_⟩
  rw [shadow_eq_affine_pairs]
  exact (affine_family_counts coord).2

/-- In particular there are examples on 12q vertices for every prime q at
least 12. Their excess over the shadow is q², or (12q)² / 144. -/
theorem prime_field_family (q : ℕ) [Fact q.Prime] (large : 12 ≤ q) :
    Fintype.card (Fin 12 × ZMod q)=12*q ∧
    ∃ H : Finset (Finset (Fin 12 × ZMod q)), (∀ e∈H,e.card=3) ∧ ¬H.HasRepeatedDisjointUnion ∧
      H.card=31*q^2 ∧ (pairShadow H).card=30*q^2 := by
  have size : Fintype.card (ZMod q)=q := ZMod.card q
  let coord : Fin 12 ↪ ZMod q :=
    (Fin.castLEEmb (show 12 ≤ Fintype.card (ZMod q) by simpa [size] using large)).trans
      (Fintype.equivFin (ZMod q)).symm.toEmbedding
  exact ⟨by simp [size],by simpa [size] using quadratic_shadow_defect coord⟩

end KoaOkano.ShadowPacking
