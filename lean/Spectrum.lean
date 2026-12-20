import Triples
import Pairs
namespace PAP01
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
open Matrix Polynomial Function

theorem sizes :
    Fintype.card (Vertex 2) = 12 ∧ Fintype.card (Vertex 3) = 24 ∧
    Fintype.card (Vertex 4) = 24 := by
  simp only [dimensions]
  exact ⟨rfl,rfl,rfl⟩

theorem spectraA (g : Mask) (h : code (law g) ∈ [45,75,180,210]) :
    (Q g 2).charpoly = X^8*(X^2-1)*(X^2-2) ∧
    (Q g 3).charpoly = X^18*(X^2-1)^3 ∧
    (Q g 4).charpoly = X^24 := by
  have fam : family (code (law g)) = .startA := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h <;> rw [h] <;> rfl
  obtain ⟨s,t,e⟩ := (representatives g).1 fam
  rw [cpConj e 2, cpConj e 3, cpConj e 4]
  exact ⟨pairApoly, tripleApoly, quadRep gA (Or.inl rfl)⟩

theorem spectraB (g : Mask) (h : code (law g) ∈ [30,120,135,225]) :
    (Q g 2).charpoly = X^8*(X-1)*(X^3-X^2-2) ∧
    (Q g 3).charpoly = X^18*(X^3-1)^2 ∧
    (Q g 4).charpoly = X^24 := by
  have fam : family (code (law g)) = .startB := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h <;> rw [h] <;> rfl
  obtain ⟨s,t,e⟩ := (representatives g).2 fam
  rw [cpConj e 2, cpConj e 3, cpConj e 4]
  exact ⟨pairBpoly, tripleBpoly, quadRep gB (Or.inr rfl)⟩

end PAP01
#print PAP01.sizes
#print axioms PAP01.sizes
#print PAP01.spectraA
#print axioms PAP01.spectraA
#print PAP01.spectraB
#print axioms PAP01.spectraB
