import Blocks
namespace PAP01
open Matrix Function
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def cubicSum : ℕ → ℕ
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | n+3 => cubicSum (n+2) + 2*cubicSum n

def halfB (n : ℕ) := (1+cubicSum n)/2
def flag (d n : ℕ) : ℕ := if d ∣ n then 1 else 0

theorem cubicRec (n : ℕ) : cubicSum (n+3) = cubicSum (n+2)+2*cubicSum n := by
  rw [cubicSum]

theorem plusARec (n : ℕ) : tp matAPlus (n+3) = 2 * tp matAPlus (n+1) - 1 := by
  have eq : matAPlus^4 = matAPlus^3 + (2:ℤ) • matAPlus^2 - (2:ℤ) • matAPlus :=
    Matrix.ext (by decide +kernel)
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h := congrArg (fun M => trace (M * matAPlus^n)) eq
    simp only [add_mul, sub_mul, smul_mul_assoc, ← pow_add, ← pow_succ',
      trace_sub, trace_add, trace_smul, smul_eq_mul] at h
    simp only [tp] at *
    rw [show 4+n=n+4 by omega, show 3+n=n+3 by omega, show 2+n=n+2 by omega] at h
    change trace (matAPlus^(n+4)) = 2*trace (matAPlus^(n+2)) - 1
    linear_combination h + ih

theorem minusARec (n : ℕ) : tp matAMinus (n+2) = -tp matAMinus (n+1) := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    have eq : matAMinus^3 = -(matAMinus^2) := Matrix.ext (by decide +kernel)
    change trace (matAMinus^(n+3)) = -trace (matAMinus^(n+2))
    rw [pow_add, eq, mul_neg, trace_neg, pow_add]

theorem plusBRec (n : ℕ) : tp matBPlus (n+4) =
    tp matBPlus (n+3) + 2*tp matBPlus (n+1) := by
  have eq : matBPlus^4 = matBPlus^3 + (2:ℤ) • matBPlus := Matrix.ext (by decide +kernel)
  simp only [tp]
  rw [pow_add, eq, mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul,
    pow_add, pow_succ matBPlus n]

theorem plusBValue (n : ℕ) : tp matBPlus (n+1) = (cubicSum (n+1) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => decide +kernel
    | j+3 =>
      rw [plusBRec, ih (j+2) (by omega), ih j (by omega), cubicRec (j+1)]
      push_cast
      rfl

theorem minusBValue (n : ℕ) : tp matBMinus (n+1) = 1 := by
  match n with
  | 0 | 1 => decide +kernel
  | j+2 =>
    have eq : matBMinus^4 = matBMinus^3 := Matrix.ext (by decide +kernel)
    have e (m : ℕ) : matBMinus^(m+3) = matBMinus^3 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [show m+1+3 = m+3+1 by omega, pow_succ, ih]
        exact eq
    change trace (matBMinus^(j+3)) = 1
    rw [e]
    decide +kernel

theorem valuesA (n : ℕ) :
    tp matAPlus (n+1) = (if 2 ∣ n+1 then 1+2*2^((n+1)/2) else 1) ∧
    tp matAMinus (n+1) = (if 2 ∣ n+1 then 1 else -1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more n ih _ =>
    change tp matAPlus (n+3) = _ ∧ tp matAMinus (n+3) = _
    rw [plusARec, minusARec (n+1), minusARec n, ih.1, ih.2]
    have e : (n+2+1)/2 = (n+1)/2 + 1 := by omega
    rw [e, pow_succ]
    split_ifs <;> omega

theorem periodTrace {d : ℕ} (M : Sq (Fin d)) (r : ℕ) (h : M^r = 1) (n : ℕ) :
    tp M n = tp M (n%r) := by
  unfold tp
  calc
    trace (M^n) = trace (M^(n%r+r*(n/r))) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, Matrix.mul_one]

theorem swaps (n : ℕ) : tp swapTwo n = 2 * (flag 2 n : ℤ) := by
  have p : swapTwo^2 = 1 := Matrix.ext (by decide +kernel)
  rw [periodTrace swapTwo 2 p, flag]
  by_cases h : 2 ∣ n
  · rw [if_pos h, Nat.mod_eq_zero_of_dvd h]; decide +kernel
  · rw [if_neg h, show n%2=1 by omega]; decide +kernel

theorem turns (n : ℕ) : tp turnThree n = 3 * (flag 3 n : ℤ) := by
  have p : turnThree^3 = 1 := Matrix.ext (by decide +kernel)
  rw [periodTrace turnThree 3 p, flag]
  by_cases h : 3 ∣ n
  · rw [if_pos h, Nat.mod_eq_zero_of_dvd h]; decide +kernel
  · rw [if_neg h]
    rcases (show n%3=1 ∨ n%3=2 by omega) with e|e <;> rw [e] <;> decide +kernel

end PAP01
#print PAP01.cubicSum
#print PAP01.halfB
#print PAP01.flag
#print PAP01.cubicRec
#print axioms PAP01.cubicRec
#print PAP01.plusARec
#print axioms PAP01.plusARec
#print PAP01.minusARec
#print axioms PAP01.minusARec
#print PAP01.plusBRec
#print axioms PAP01.plusBRec
#print PAP01.plusBValue
#print axioms PAP01.plusBValue
#print PAP01.minusBValue
#print axioms PAP01.minusBValue
#print PAP01.valuesA
#print axioms PAP01.valuesA
#print PAP01.periodTrace
#print axioms PAP01.periodTrace
#print PAP01.swaps
#print axioms PAP01.swaps
#print PAP01.turns
#print axioms PAP01.turns
