import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination

namespace PAP01
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev Pair := Bool × Bool
abbrev Mask := Bool × Bool × Bool × Bool
abbrev Rule := Bool → Bool → Bool → Bool
def allPairs : Mask := (true,true,true,true)
def bit (m : Mask) (c r : Bool) : Bool :=
  if c then (if r then m.2.2.2 else m.2.2.1) else (if r then m.2.1 else m.1)
def value (m : Mask) : ℕ :=
  m.1.toNat + 2*m.2.1.toNat + 4*m.2.2.1.toNat + 8*m.2.2.2.toNat
def row (f : Rule) (l : Bool) : Mask :=
  (f l false false, f l false true, f l true false, f l true true)
def code (f : Rule) := value (row f false) + 16 * value (row f true)
def law (g : Mask) : Rule := fun l c r => l ^^ bit g c r
def leftPerm (f : Rule) := ∀ c r, f false c r ≠ f true c r

theorem parameterize (f : Rule) : leftPerm f ↔ ∃! g, f = law g := by
  have low (g : Mask) : row (law g) false = g := by
    rcases g with ⟨a,b,c,d⟩
    simp [row, law, bit]
  constructor
  · intro h
    refine ⟨row f false, ?_, ?_⟩
    · funext l c r
      have hb : bit (row f false) c r = f false c r := by cases c <;> cases r <;> rfl
      unfold law
      rw [hb]
      specialize h c r
      cases l <;> cases h0 : f false c r <;> cases h1 : f true c r <;> simp_all
    · rintro g rfl
      exact (low g).symm
  · rintro ⟨g,rfl,_⟩ c r
    unfold law
    cases bit g c r <;> decide

theorem indexing : ∀ g : Mask, code (law g) = value g + 16*(15-value g) := by
  decide +kernel

theorem uniqueCode : ∀ g h : Mask, code (law g) = code (law h) → g = h := by
  decide +kernel

theorem sixteen : Fintype.card Mask = 16 := by simp [Mask]

def step (g : Mask) (y : Bool) (p : Pair) : Pair := (y ^^ bit g p.1 p.2, p.1)
def index (p : Pair) := 2*p.1.toNat + p.2.toNat
theorem inverseRule : ∀ (g : Mask) (l c r y : Bool),
    (law g l c r = y ↔ step g y (c,r) = (l,c)) ∧
    index (step g y (c,r)) = 2*(y ^^ bit g c r).toNat + index (c,r)/2 := by
  decide +kernel

def has (p : Mask) (a : Pair) : Prop := bit p a.1 a.2 = true
def reaches (g p : Mask) (y l c : Bool) : Bool :=
  (bit p c false && (law g l c false == y)) ||
  (bit p c true && (law g l c true == y))
def image (g p : Mask) (y : Bool) : Mask :=
  (reaches g p y false false, reaches g p y false true,
   reaches g p y true false, reaches g p y true true)

theorem exactImage (g p : Mask) (y : Bool) (a : Pair) :
    has (image g p y) a ↔ ∃ b, has p b ∧ step g y b = a := by
  obtain ⟨l,c⟩ := a
  have e : bit (image g p y) l c = reaches g p y l c := by
    cases l <;> cases c <;> rfl
  unfold has
  rw [show bit (image g p y) (l,c).1 (l,c).2 = _ from e]
  simp only [reaches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨h,q⟩|⟨h,q⟩)
    · exact ⟨(c,false), h, (inverseRule g l c false y).1.mp q⟩
    · exact ⟨(c,true), h, (inverseRule g l c true y).1.mp q⟩
  · rintro ⟨⟨d,r⟩,h,q⟩
    have dc : d = c := congrArg Prod.snd q
    subst d
    have hr := (inverseRule g l c r y).1.mpr q
    cases r
    · exact Or.inl ⟨h,hr⟩
    · exact Or.inr ⟨h,hr⟩

def large (p : Mask) : Bool :=
  decide (2 ≤ p.1.toNat + p.2.1.toNat + p.2.2.1.toNat + p.2.2.2.toNat)

theorem large_iff : ∀ p : Mask, large p = true ↔
    ∃ a b : Pair, a ≠ b ∧ bit p a.1 a.2 = true ∧ bit p b.1 b.2 = true := by
  decide +kernel

def scan (g : Mask) : (k : ℕ) → Mask → (Fin k → Bool) → Mask
  | 0, p, _ => p
  | k+1, p, w => scan g k (image g p (w 0)) (Fin.tail w)

theorem full (a : Pair) : has allPairs a := by
  rcases a with ⟨c,r⟩
  cases c <;> cases r <;> rfl

def count (g p : Mask) (k : ℕ) : ℤ :=
  ∑ w : Fin k → Bool, if large (scan g k p w) then (1 : ℤ) else 0

theorem zeroCount (g p : Mask) : count g p 0 = if large p then 1 else 0 := by
  cases h : large p <;> simp [count, scan, h]

theorem splitCount (g p : Mask) (k : ℕ) :
    count g p (k+1) = count g (image g p false) k + count g (image g p true) k := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp [scan, Fin.consEquiv, add_comm]

def follow (g : Mask) : (k : ℕ) → Pair → (Fin k → Bool) → Pair
  | 0, a, _ => a
  | k+1, a, w => follow g k (step g (w 0) a) (Fin.tail w)

theorem scanImage (g : Mask) (k : ℕ) (p : Mask) (w : Fin k → Bool) (a : Pair) :
    has (scan g k p w) a ↔ ∃ b, has p b ∧ follow g k b w = a := by
  induction k generalizing p with
  | zero => simp [scan, follow]
  | succ k ih =>
    rw [scan, ih]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨b,hb,rfl⟩ := (exactImage _ _ _ _).mp hv
      exact ⟨b,hb,h⟩
    · rintro ⟨b,hb,h⟩
      exact ⟨_, (exactImage _ _ _ _).mpr ⟨b,hb,rfl⟩, h⟩

theorem survives (g : Mask) (k : ℕ) (w : Fin k → Bool) :
    large (scan g k allPairs w) = true ↔
      ∃ a b, follow g k a w ≠ follow g k b w := by
  rw [large_iff]
  change (∃ a b, a ≠ b ∧ has (scan g k allPairs w) a ∧ has (scan g k allPairs w) b) ↔ _
  simp only [scanImage, full, true_and]
  constructor
  · rintro ⟨_,_,hne,⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨a,b,hne⟩
  · rintro ⟨a,b,h⟩
    exact ⟨_,_,h,⟨a,rfl⟩,⟨b,rfl⟩⟩

theorem cardinal (g : Mask) (k : ℕ) : count g allPairs k =
    ((Finset.univ.filter (fun w : Fin k → Bool =>
      ∃ a b, follow g k a w ≠ follow g k b w)).card : ℤ) := by
  unfold count
  simp only [survives, Finset.sum_boole]

-- Tags identify continuation counts. Outside is never used from a full mask.
inductive Tag where
  | outside | dead | leaf | shift | affine | startA | ha | ja | startB | hb | eb | jb
  deriving DecidableEq
open Tag

def classify (g p : Mask) : Tag :=
  if !large p then dead else
  match value g, value p with
  | 0,15 | 15,15 => shift
  | 0,3 | 0,12 | 15,3 | 15,12 => leaf
  | 3,15 | 3,6 | 3,9 | 12,15 | 12,6 | 12,9
  | 5,15 | 10,15 | 6,15 | 9,15 => affine
  | 2,15 | 2,7 | 13,15 | 13,7 | 4,15 | 4,14 | 11,15 | 11,14 => startA
  | 2,13 | 2,5 | 13,13 | 13,5 | 4,11 | 4,10 | 11,11 | 11,10 => ha
  | 2,3 | 13,3 | 4,12 | 11,12 => ja
  | 1,15 | 1,7 | 14,15 | 14,7 | 7,15 | 7,14 | 8,15 | 8,14 => startB
  | 1,13 | 1,9 | 1,5 | 14,13 | 14,9 | 14,5
  | 7,11 | 7,9 | 7,10 | 8,11 | 8,9 | 8,10 => hb
  | 1,6 | 14,6 | 7,6 | 8,6 => eb
  | 1,3 | 14,3 | 7,12 | 8,12 => jb
  | 1,12 | 14,12 | 7,3 | 8,3 | 2,12 | 13,12 | 4,3 | 11,3 => leaf
  | _,_ => outside

def edges : Tag → Tag × Tag
  | outside => (outside,outside)
  | dead | leaf => (dead,dead)
  | shift => (leaf,leaf)
  | affine => (affine,affine)
  | startA => (startA,ha)
  | ha => (leaf,ja)
  | ja => (ha,ha)
  | startB => (startB,hb)
  | hb => (hb,eb)
  | eb => (leaf,jb)
  | jb => (hb,hb)

def initial (t : Tag) : ℤ := if t = dead then 0 else 1

theorem baseTable : ∀ g p : Mask, classify g p ≠ outside →
    (if large p then (1 : ℤ) else 0) = initial (classify g p) := by
  decide +kernel

theorem transitions : ∀ g p : Mask, classify g p ≠ outside →
    let a := classify g (image g p false)
    let b := classify g (image g p true)
    a ≠ outside ∧ b ≠ outside ∧
    (edges (classify g p) = (a,b) ∨ edges (classify g p) = (b,a)) := by
  decide +kernel

def family : ℕ → Tag
  | 15 | 240 => shift
  | 45 | 75 | 180 | 210 => startA
  | 30 | 120 | 135 | 225 => startB
  | 60 | 90 | 105 | 150 | 165 | 195 => affine
  | _ => outside

theorem starts : ∀ g : Mask, classify g allPairs = family (code (law g)) ∧
    classify g allPairs ≠ outside := by decide +kernel

def continuations : ℕ → Tag → ℤ
  | 0, t => initial t
  | k+1, t => continuations k (edges t).1 + continuations k (edges t).2

theorem allLengths (g p : Mask) (k : ℕ) (h : classify g p ≠ outside) :
    count g p k = continuations k (classify g p) := by
  induction k generalizing p with
  | zero => rw [zeroCount, continuations, baseTable g p h]
  | succ k ih =>
    obtain ⟨a,b,e⟩ := transitions g p h
    rw [splitCount, ih _ a, ih _ b, continuations]
    rcases e with e|e
    · rw [e]
    · rw [e, add_comm]

theorem wordLaw (g : Mask) (k : ℕ) :
    count g allPairs k = continuations k (family (code (law g))) := by
  rw [allLengths g allPairs k (starts g).2, (starts g).1]

-- A zero output in these two displays means fewer than two surviving pairs.
def liveMask (p : Mask) := if large p then value p else 0
def displayRow (g p : Mask) :=
  (value p, liveMask (image g p false), liveMask (image g p true))

theorem table45 :
    [(true,true,true,true),
     (true,false,true,true),
     (true,true,true,false),
     (false,false,true,true),
     (true,true,false,false),
     (true,false,true,false)].map (displayRow (true,false,true,true)) =
    [(15,13,7), (13,12,3), (7,13,7), (12,0,0), (3,5,5), (5,12,3)] := by
  decide +kernel

theorem table30 :
    [(true,true,true,true),
     (true,false,true,true),
     (true,true,true,false),
     (true,false,false,true),
     (false,true,true,false),
     (false,false,true,true),
     (true,true,false,false),
     (true,false,true,false)].map (displayRow (false,true,true,true)) =
    [(15,13,7), (13,9,6), (7,13,7), (9,9,6), (6,12,3), (12,0,0), (3,5,5), (5,9,6)] := by
  decide +kernel

noncomputable section
open PowerSeries
abbrev Series := PowerSeries ℤ
local notation "z" => (PowerSeries.X : Series)
def G (t : Tag) : Series := PowerSeries.mk (fun k => continuations k t)
def A (g : Mask) : Series := PowerSeries.mk (count g allPairs)

theorem mainSeries (g : Mask) : A g = G (family (code (law g))) := by
  apply PowerSeries.ext
  intro n
  simp only [A, G, coeff_mk, wordLaw]

theorem deadZero : G dead = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [G, coeff_mk, map_zero]
  induction n with
  | zero => rfl
  | succ n ih => simp [continuations, edges, ih]

theorem equation (t : Tag) (h : t ≠ dead) :
    G t = 1 + z * (G (edges t).1 + G (edges t).2) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_add, coeff_zero_X_mul, coeff_zero_one, add_zero]
    simp [G, continuations, initial, h]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, map_add]
    simp only [G, coeff_mk, continuations]

theorem leafOne : G leaf = 1 := by
  simpa [edges, deadZero] using equation leaf (by decide)

theorem shiftSeries : G shift = 1 + 2*z := by
  have h : G shift = 1 + z * (G leaf + G leaf) := equation shift (by decide)
  rw [h, leafOne]
  ring

theorem affineSeries : (1-2*z) * G affine = 1 := by
  have h : G affine = 1 + z * (G affine + G affine) := equation affine (by decide)
  linear_combination h

theorem seriesA : (1-z)*(1-2*z^2)*G startA = 1+z := by
  have a : G startA = 1 + z * (G startA + G ha) := equation startA (by decide)
  have b : G ha = 1 + z * (G leaf + G ja) := equation ha (by decide)
  have c : G ja = 1 + z * (G ha + G ha) := equation ja (by decide)
  rw [leafOne] at b
  linear_combination (1-2*z^2)*a + z*b + z^2*c

theorem seriesB : (1-z)*(1-z-2*z^3)*G startB = 1+z^2 := by
  have a : G startB = 1 + z * (G startB + G hb) := equation startB (by decide)
  have b : G hb = 1 + z * (G hb + G eb) := equation hb (by decide)
  have c : G eb = 1 + z * (G leaf + G jb) := equation eb (by decide)
  have d : G jb = 1 + z * (G hb + G hb) := equation jb (by decide)
  rw [leafOne] at c
  linear_combination (1-z-2*z^3)*a + z*b + z^2*c + z^3*d

def numerator : Tag → Series
  | shift => 1+2*z
  | startA => 1+z
  | startB => 1+z^2
  | affine => 1
  | _ => 0

def denominator : Tag → Series
  | shift => 1
  | startA => (1-z)*(1-2*z^2)
  | startB => (1-z)*(1-z-2*z^3)
  | affine => 1-2*z
  | _ => 1

theorem unitDen (t : Tag) : IsUnit (denominator t) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  cases t <;> simp [denominator]

theorem coverage : ∀ g : Mask, let t := family (code (law g))
    t = shift ∨ t = startA ∨ t = startB ∨ t = affine := by decide +kernel

theorem rationalSeries (g : Mask) :
    let t := family (code (law g))
    denominator t * A g = numerator t := by
  dsimp only
  rw [mainSeries]
  rcases coverage g with h|h|h|h
  · rw [h, denominator, numerator, one_mul, shiftSeries]
  · rw [h]; exact seriesA
  · rw [h]; exact seriesB
  · rw [h]; exact affineSeries

theorem uniqueSeries (g : Mask) (s : Series) :
    let t := family (code (law g))
    denominator t * s = numerator t ↔ s = A g := by
  dsimp only
  rw [← show denominator (family (code (law g))) * A g =
    numerator (family (code (law g))) from rationalSeries g]
  exact (unitDen _).mul_right_inj

theorem scanLaw (f : Rule) (h : leftPerm f) (s : Series) :
    denominator (family (code f)) * s = numerator (family (code f)) ↔
    ∀ k, coeff k s = ((Finset.univ.filter (fun w : Fin k → Bool =>
      ∃ a b, follow (row f false) k a w ≠ follow (row f false) k b w)).card : ℤ) := by
  obtain ⟨g,rfl,_⟩ := (parameterize f).mp h
  have hg : row (law g) false = g := by
    rcases g with ⟨a,b,c,d⟩
    simp [row, law, bit]
  rw [hg, show (denominator (family (code (law g))) * s =
    numerator (family (code (law g))) ↔ s = A g) from uniqueSeries g s]
  constructor
  · rintro rfl k
    rw [A, coeff_mk, cardinal]
  · intro he
    apply PowerSeries.ext
    intro k
    rw [A, coeff_mk, cardinal, he]

theorem boundaries : ∀ g : Mask, count g allPairs 0 = 1 ∧ count g allPairs 1 = 2 := by
  intro g
  rw [wordLaw, wordLaw]
  rcases coverage g with h|h|h|h <;> rw [h] <;> decide

theorem shiftTail (g : Mask) (h : family (code (law g)) = shift) (k : ℕ) :
    count g allPairs (k+2) = 0 := by
  have hd : continuations k dead = 0 := by
    have eq := congrArg (coeff k) deadZero
    simpa [G] using eq
  rw [wordLaw, h]
  simp [continuations, edges, hd]

theorem affineCount (g : Mask) (h : family (code (law g)) = affine) (k : ℕ) :
    count g allPairs k = 2^k := by
  rw [wordLaw, h]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [continuations, edges, ih, pow_succ]
    ring

theorem allCodes (n : ℕ) : (∃ f, leftPerm f ∧ code f = n) ↔
    n ∈ [15,240,45,75,180,210,30,120,135,225,60,90,105,150,165,195] := by
  have enum : ∀ g : Mask, code (law g) ∈
      [15,240,45,75,180,210,30,120,135,225,60,90,105,150,165,195] := by decide +kernel
  constructor
  · rintro ⟨f,h,rfl⟩
    obtain ⟨g,rfl,_⟩ := (parameterize f).mp h
    exact enum g
  · intro h
    suffices ∃ g : Mask, code (law g) = n by
      obtain ⟨g,rfl⟩ := this
      refine ⟨law g, ?_, rfl⟩
      intro c r
      unfold law
      cases bit g c r <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end
end PAP01

#print PAP01.Pair
#print PAP01.Mask
#print PAP01.Rule
#print PAP01.allPairs
#print PAP01.bit
#print PAP01.value
#print PAP01.row
#print PAP01.code
#print PAP01.law
#print PAP01.leftPerm
#print PAP01.step
#print PAP01.index
#print PAP01.has
#print PAP01.reaches
#print PAP01.image
#print PAP01.large
#print PAP01.scan
#print PAP01.count
#print PAP01.follow
#print PAP01.classify
#print PAP01.edges
#print PAP01.initial
#print PAP01.family
#print PAP01.continuations
#print PAP01.liveMask
#print PAP01.displayRow
#print PAP01.Series
#print PAP01.G
#print PAP01.A
#print PAP01.numerator
#print PAP01.denominator
#print PAP01.table45
#print axioms PAP01.table45
#print PAP01.table30
#print axioms PAP01.table30
#print PAP01.parameterize
#print axioms PAP01.parameterize
#print PAP01.indexing
#print axioms PAP01.indexing
#print PAP01.uniqueCode
#print axioms PAP01.uniqueCode
#print PAP01.sixteen
#print axioms PAP01.sixteen
#print PAP01.inverseRule
#print axioms PAP01.inverseRule
#print PAP01.exactImage
#print axioms PAP01.exactImage
#print PAP01.large_iff
#print axioms PAP01.large_iff
#print PAP01.full
#print axioms PAP01.full
#print PAP01.zeroCount
#print axioms PAP01.zeroCount
#print PAP01.splitCount
#print axioms PAP01.splitCount
#print PAP01.scanImage
#print axioms PAP01.scanImage
#print PAP01.survives
#print axioms PAP01.survives
#print PAP01.cardinal
#print axioms PAP01.cardinal
#print PAP01.baseTable
#print axioms PAP01.baseTable
#print PAP01.transitions
#print axioms PAP01.transitions
#print PAP01.starts
#print axioms PAP01.starts
#print PAP01.allLengths
#print axioms PAP01.allLengths
#print PAP01.wordLaw
#print axioms PAP01.wordLaw
#print PAP01.mainSeries
#print axioms PAP01.mainSeries
#print PAP01.deadZero
#print axioms PAP01.deadZero
#print PAP01.equation
#print axioms PAP01.equation
#print PAP01.leafOne
#print axioms PAP01.leafOne
#print PAP01.shiftSeries
#print axioms PAP01.shiftSeries
#print PAP01.affineSeries
#print axioms PAP01.affineSeries
#print PAP01.seriesA
#print axioms PAP01.seriesA
#print PAP01.seriesB
#print axioms PAP01.seriesB
#print PAP01.unitDen
#print axioms PAP01.unitDen
#print PAP01.coverage
#print axioms PAP01.coverage
#print PAP01.rationalSeries
#print axioms PAP01.rationalSeries
#print PAP01.uniqueSeries
#print axioms PAP01.uniqueSeries
#print PAP01.scanLaw
#print axioms PAP01.scanLaw
#print PAP01.boundaries
#print axioms PAP01.boundaries
#print PAP01.shiftTail
#print axioms PAP01.shiftTail
#print PAP01.affineCount
#print axioms PAP01.affineCount
#print PAP01.allCodes
#print axioms PAP01.allCodes

