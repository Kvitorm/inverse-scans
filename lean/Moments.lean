import Powers
namespace PAP01
open Matrix Function
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def FamA (g : Mask) := code (law g) ∈ [45,75,180,210]
def FamB (g : Mask) := code (law g) ∈ [30,120,135,225]

theorem liftA (g : Mask) (h : FamA g) (n k : ℕ) [NeZero n] :
    (moment g n k : ℤ) = tp (Q gA k) n := by
  have fam : family (code (law g)) = .startA := by
    simp only [FamA, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h <;> rw [h] <;> rfl
  obtain ⟨s,t,e⟩ := (representatives g).1 fam
  exact (traceLaw g n k).trans (tpConj e k n)

theorem liftB (g : Mask) (h : FamB g) (n k : ℕ) [NeZero n] :
    (moment g n k : ℤ) = tp (Q gB k) n := by
  have fam : family (code (law g)) = .startB := by
    simp only [FamB, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h <;> rw [h] <;> rfl
  obtain ⟨s,t,e⟩ := (representatives g).2 fam
  exact (traceLaw g n k).trans (tpConj e k n)

theorem momentsA (g : Mask) (h : FamA g) (n : ℕ) [NeZero n] :
    moment g n 2 = (if 2 ∣ n then 2+2*2^(n/2) else 0) ∧
    moment g n 3 = 6*flag 2 n ∧ moment g n 4 = 0 := by
  refine ⟨?_,?_,?_⟩
  · apply Int.ofNat_inj.mp
    rw [liftA g h, coreA]
    obtain _|m := n
    · exact (NeZero.ne 0 rfl).elim
    rw [(valuesA m).1, (valuesA m).2]
    split <;> push_cast
    ring
  · apply Int.ofNat_inj.mp
    rw [liftA g h, cyclesA, swaps]
    push_cast
    ring
  · apply Int.ofNat_inj.mp
    rw [liftA g h, quadZero gA (by decide +kernel)]
    simp [tp, zero_pow (NeZero.ne n)]

theorem momentsB (g : Mask) (h : FamB g) (n : ℕ) [NeZero n] :
    moment g n 2 = 1+cubicSum n ∧
    moment g n 3 = 6*flag 3 n ∧ moment g n 4 = 0 := by
  refine ⟨?_,?_,?_⟩
  · apply Int.ofNat_inj.mp
    rw [liftB g h, coreB]
    obtain _|m := n
    · exact (NeZero.ne 0 rfl).elim
    rw [plusBValue, minusBValue]
    push_cast
    ring
  · apply Int.ofNat_inj.mp
    rw [liftB g h, cyclesB, turns]
    push_cast
    ring
  · apply Int.ofNat_inj.mp
    rw [liftB g h, quadZero gB (by decide +kernel)]
    simp [tp, zero_pow (NeZero.ne n)]

end PAP01
#print PAP01.FamA
#print PAP01.FamB
#print PAP01.liftA
#print axioms PAP01.liftA
#print PAP01.liftB
#print axioms PAP01.liftB
#print PAP01.momentsA
#print axioms PAP01.momentsA
#print PAP01.momentsB
#print axioms PAP01.momentsB
