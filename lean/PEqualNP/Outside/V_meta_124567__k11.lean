import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.V_meta_124567__k11

namespace FrontierBase

namespace BuildSymmetry

variable {α : Type*} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : Nat → Finset α → Prop
  | 0, available => goal ∈ available
  | n + 1, available => build ops goal n available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
        ∃ z ∈ ops a b, build ops goal n (insert z available)

end BuildSymmetry

namespace CircuitSupport

open BuildSymmetry

variable {α : Type*} [DecidableEq α]

def predecessor (after : Finset α) (a b z : α) : Finset α :=
  insert a (insert b (after.erase z))

def Used (ops : α → α → Finset α) (goal : α) : Nat → Finset α → Prop
  | 0, before => before = {goal}
  | n + 1, before => ∃ (after : Finset α) (a b z : α),
      a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ ops a b ∧ z ∈ after ∧
      Used ops goal n after ∧ before = predecessor after a b z

theorem Used.done {ops : α → α → Finset α} {goal : α} : Used ops goal 0 {goal} := rfl

theorem Used.merge {ops : α → α → Finset α} {goal : α}
    {after : Finset α} {a b z : α} {n : Nat}
    (different : a ≠ b) (newA : z ≠ a) (newB : z ≠ b) (valid : z ∈ ops a b)
    (consumed : z ∈ after) (rest : Used ops goal n after) :
    Used ops goal (n + 1) (predecessor after a b z) :=
  ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩

theorem build_more_inputs (ops : α → α → Finset α) (goal : α) (fuel : Nat)
    {t s : Finset α} (within : t ⊆ s) (h : build ops goal fuel t) :
    build ops goal fuel s := by
  induction fuel generalizing t s with
  | zero => exact within h
  | succ fuel ih =>
      rcases h with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
      · exact Or.inl (ih within fewer)
      · refine Or.inr ⟨a, within a_mem, b, within b_mem, different, z, valid, ?_⟩
        exact ih (Finset.insert_subset_insert _ within) next

theorem Used.to_build {ops : α → α → Finset α} {goal : α} {n : Nat} {s : Finset α}
    (used : Used ops goal n s) : build ops goal n s := by
  induction n generalizing s with
  | zero =>
      change s = {goal} at used
      subst s
      exact Finset.mem_singleton_self goal
  | succ n ih =>
      obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
      refine Or.inr ⟨a, by simp [predecessor], b, by simp [predecessor],
        different, z, valid, ?_⟩
      apply build_more_inputs ops goal n _ (ih rest)
      intro w hw
      by_cases new : w = z
      · subst w
        exact Finset.mem_insert_self _ _
      · simp [predecessor, Finset.mem_insert, Finset.mem_erase, new, hw]

theorem Used.card_le {ops : α → α → Finset α} {goal : α} {n : Nat} {s : Finset α}
    (used : Used ops goal n s) : s.card ≤ n + 1 := by
  induction n generalizing s with
  | zero =>
      change s = {goal} at used
      subst s
      simp
  | succ n ih =>
      obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
      have bound := ih rest
      have first := Finset.card_insert_le (s := insert b (after.erase z)) (a := a)
      have second := Finset.card_insert_le (s := after.erase z) (a := b)
      have erased := Finset.card_erase_add_one consumed
      change (insert a (insert b (after.erase z))).card ≤ n + 1 + 1
      omega

theorem extract_used (ops : α → α → Finset α) (goal : α) (fuel : Nat)
    (available : Finset α) (derived : build ops goal fuel available) :
    ∃ n ≤ fuel, ∃ inputs ⊆ available, Used ops goal n inputs := by
  induction fuel generalizing available with
  | zero =>
      exact ⟨0, Nat.le_refl _, {goal}, Finset.singleton_subset_iff.mpr derived, .done⟩
  | succ fuel ih =>
      rcases derived with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
      · obtain ⟨n, hn, inputs, included, used⟩ := ih available fewer
        exact ⟨n, by omega, inputs, included, used⟩
      · obtain ⟨n, hn, inputs, included, used⟩ := ih (insert z available) next
        by_cases needsZ : z ∈ inputs ∧ z ∉ available
        · rcases needsZ with ⟨consumed, fresh⟩
          refine ⟨n + 1, by omega, predecessor inputs a b z, ?_,
            .merge different (fun h => fresh (h.symm ▸ a_mem))
              (fun h => fresh (h.symm ▸ b_mem)) valid consumed used⟩
          intro w hw
          simp only [predecessor, Finset.mem_insert, Finset.mem_erase] at hw
          rcases hw with rfl | rfl | ⟨neq, mem⟩
          · exact a_mem
          · exact b_mem
          · exact (Finset.mem_insert.mp (included mem)).resolve_left neq
        · refine ⟨n, by omega, inputs, ?_, used⟩
          intro w hw
          rcases Finset.mem_insert.mp (included hw) with rfl | old
          · exact Classical.byContradiction fun fresh => needsZ ⟨hw, fresh⟩
          · exact old

theorem predecessor_excludes_new (after : Finset α) (a b z : α)
    (newA : z ≠ a) (newB : z ≠ b) : z ∉ predecessor after a b z := by
  simp [predecessor, newA, newB]

end CircuitSupport

namespace FrontierChecker

open CircuitSupport
variable {α : Type*} [DecidableEq α]

def retained (A : Finset α) (a b : α) (keepA keepB : Bool) : Finset α :=
  let noA := if keepA then A else A.erase a
  if keepB then noA else noA.erase b

theorem retained_from_predecessor (after : Finset α) (a b z : α)
    (different : a ≠ b) (newA : z ≠ a) (newB : z ≠ b) (existsZ : z ∈ after) :
    insert z (retained (predecessor after a b z) a b (decide (a ∈ after))
      (decide (b ∈ after))) = after := by
  ext w
  by_cases inA : a ∈ after <;> by_cases inB : b ∈ after <;>
    by_cases wa : w = a <;> by_cases wb : w = b <;> by_cases wz : w = z <;>
    subst_vars <;> simp_all [retained, predecessor]

end FrontierChecker

namespace AnchorFrontier

open FrontierChecker
private abbrev Wire := BitVec 36

def retainList (xs : List Wire) (a b : Wire) (keepA keepB : Bool) : List Wire :=
  xs.filter (fun w => (keepA || w != a) && (keepB || w != b))

theorem retainList_set (xs : List Wire) (a b : Wire) (keepA keepB : Bool) :
    (retainList xs a b keepA keepB).toFinset = retained xs.toFinset a b keepA keepB := by
  cases keepA <;> cases keepB <;>
    ext w <;> simp [retainList, retained, and_comm, and_left_comm, and_assoc]

theorem retainList_swap (xs : List Wire) (a b : Wire) (keepA keepB : Bool) :
    retainList xs a b keepA keepB = retainList xs b a keepB keepA := by
  simp only [retainList, Bool.and_comm]

def keeps : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true), (true, true)]

theorem pair_keeps (a b : Bool) : (a, b) ∈ keeps := by
  cases a <;> cases b <;> decide

end AnchorFrontier

namespace FrontierCert

variable {width : Nat}

def orderedInsert (x : BitVec width) : List (BitVec width) → List (BitVec width)
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: orderedInsert x ys

def sorted : List (BitVec width) → List (BitVec width)
  | [] => []
  | x :: xs => orderedInsert x (sorted xs)

theorem orderedInsert_toFinset (x : BitVec width) (xs : List (BitVec width)) :
    (orderedInsert x xs).toFinset = insert x xs.toFinset := by
  induction xs with
  | nil => simp [orderedInsert]
  | cons y ys ih =>
      by_cases comparison : x.toNat ≤ y.toNat
      · simp [orderedInsert, comparison]
      · simp [orderedInsert, comparison, ih, Finset.insert_comm]

theorem sorted_toFinset (xs : List (BitVec width)) : (sorted xs).toFinset = xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sorted, orderedInsert_toFinset, ih]

end FrontierCert

namespace NormalizeCircuits

open BuildSymmetry PEqualNP.CircuitLowerBounds

def gateValue {ι : Type*} (g : Gate) (wires : ι → List Bool) : ι → Bool := fun i =>
  g.op.eval (g.inputs.map fun j => (wires i).getD j false)

def advance {ι : Type*} (g : Gate) (wires : ι → List Bool) (i : ι) : List Bool :=
  wires i ++ [gateValue g wires i]

variable {α : Type*} [DecidableEq α]

theorem build_more_fuel (ops : α → α → Finset α) (goal : α) (available : Finset α)
    {fuel limit : Nat} (bound : fuel ≤ limit) (hasBuild : build ops goal fuel available) :
    build ops goal limit available := by
  induction limit with
  | zero =>
      have eq : fuel = 0 := by omega
      rwa [← eq]
  | succ limit ih =>
      by_cases last : fuel = limit + 1
      · rwa [← last]
      · exact Or.inl (ih (by omega))

end NormalizeCircuits

namespace PackedPairCover

def packBy {width n : Nat} (pick : Fin n → Fin width) (x : BitVec width) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun j => x.getLsbD (pick j).val))).cast List.length_ofFn

theorem packBy_get {width n : Nat} (pick : Fin n → Fin width) (x : BitVec width)
    (j : Fin n) : (packBy pick x).getLsbD j.val = x.getLsbD (pick j).val := by
  have inside : j.val < (List.ofFn (fun i => x.getLsbD (pick i).val)).length := by simp
  simp only [packBy, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, List.getElem_ofFn, Option.getD_some]

end PackedPairCover

namespace PhysicalMono124210

open BuildSymmetry
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open NormalizeCircuits (gateValue advance)

abbrev Wire := BitVec 36
def ops {n : Nat} (a b : BitVec n) : Finset (BitVec n) :=
  ({a &&& b, a ||| b} : Finset (BitVec n)).filter (fun z => z ≠ 0 ∧ z ≠ BitVec.allOnes n)

def input (k : Fin 12) : Wire := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040].getD k.val 0
def initial : Finset Wire := insert 0 (Finset.univ.image input)

def Supported (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private abbrev full : Wire := BitVec.allOnes 36

private def Available (wires : Finset Wire) (word : Wire) : Prop :=
  word = full ∨ word ∈ wires

private def Covers (available : Finset Wire) (wires : Fin 36 → List Bool) : Prop :=
  ∀ j, ∃ word, Available available word ∧
    ∀ r : Fin 36, word.getLsbD r.val = (wires r).getD j false

private def Step (before after : Finset Wire) : Prop :=
  after = before ∨ ∃ a ∈ before, ∃ b ∈ before, a ≠ b ∧
    ∃ z ∈ ops a b, after = insert z before

private theorem step_subset {before after : Finset Wire} (step : Step before after) :
    before ⊆ after := by
  rcases step with rfl | ⟨_, _, _, _, _, z, _, rfl⟩
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert z before

private theorem step_build {before after : Finset Wire} (step : Step before after)
    (g : Wire) (n : Nat) (w : build ops g n after) :
    build ops g (n + 1) before := by
  rcases step with rfl | ⟨a, aMem, b, bMem, distinct, z, hz, rfl⟩
  · exact Or.inl w
  · exact Or.inr ⟨a, aMem, b, bMem, distinct, z, hz, w⟩

private theorem emit_same {available : Finset Wire} {z : Wire}
    (h : Available available z) : ∃ after, Step available after ∧ Available after z :=
  ⟨available, Or.inl rfl, h⟩

private theorem emit_zero {available : Finset Wire} (anchor : 0 ∈ available) :
    ∃ after, Step available after ∧ Available after 0 := emit_same (Or.inr anchor)

private theorem emit_full (available : Finset Wire) :
    ∃ after, Step available after ∧ Available after full := emit_same (Or.inl rfl)

private theorem emit_regular {available : Finset Wire} (anchor : 0 ∈ available)
    {a b z : Wire} (ha : a ∈ available) (hb : b ∈ available) (distinct : a ≠ b)
    (generated : z ≠ 0 → z ≠ full → z ∈ ops a b) :
    ∃ after, Step available after ∧ Available after z := by
  by_cases zero : z = 0
  · subst z
    exact emit_zero anchor
  by_cases one : z = full
  · subst z
    exact emit_full available
  by_cases already : z ∈ available
  · exact emit_same (Or.inr already)
  exact ⟨insert z available, Or.inr ⟨a, ha, b, hb, distinct, z, generated zero one, rfl⟩,
    Or.inr (Finset.mem_insert_self _ _)⟩

private theorem emit_and {available : Finset Wire} (anchor : 0 ∈ available)
    {a b : Wire} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a &&& b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_and] using emit_same hb
  rcases hb with rfl | hb
  · simpa only [BitVec.and_allOnes] using emit_same (Or.inr ha)
  by_cases equal : a = b
  · subst b
    simpa only [BitVec.and_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a
    rw [show (0 : Wire) &&& b = 0 from BitVec.zero_and]
    exact emit_zero anchor
  by_cases bz : b = 0
  · subst b
    rw [show a &&& (0 : Wire) = 0 from BitVec.and_zero]
    exact emit_zero anchor
  apply emit_regular anchor ha hb equal
  intro nonzero nonfull
  unfold ops
  refine Finset.mem_filter.mpr ⟨?_, nonzero, nonfull⟩
  simp

private theorem emit_or {available : Finset Wire} (anchor : 0 ∈ available)
    {a b : Wire} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a ||| b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_or] using emit_full available
  rcases hb with rfl | hb
  · simpa only [BitVec.or_allOnes] using emit_full available
  by_cases equal : a = b
  · subst b
    simpa only [BitVec.or_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a
    rw [show (0 : Wire) ||| b = b from BitVec.zero_or]
    exact emit_same (Or.inr hb)
  by_cases bz : b = 0
  · subst b
    rw [show a ||| (0 : Wire) = a from BitVec.or_zero]
    exact emit_same (Or.inr ha)
  apply emit_regular anchor ha hb equal
  intro nonzero nonfull
  unfold ops
  refine Finset.mem_filter.mpr ⟨?_, nonzero, nonfull⟩
  simp

private theorem emit_gate (g : Gate) (supported : Supported g)
    (available : Finset Wire) (anchor : 0 ∈ available)
    (wires : Fin 36 → List Bool) (covers : Covers available wires) :
    ∃ after word, Step available after ∧ Available after word ∧
      ∀ r : Fin 36, word.getLsbD r.val = gateValue g wires r := by
  rcases g with ⟨op, inputs⟩
  rcases supported with ⟨ops, arity⟩
  change inputs.length ≤ 2 at arity
  have falseWord : ∀ r : Fin 36, (0 : Wire).getLsbD r.val = false := by simp
  have trueWord : ∀ r : Fin 36, full.getLsbD r.val = true := by intro r; simp [r.isLt]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops
  rcases ops with rfl | rfl
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, full, Or.inl rfl, Or.inl rfl, trueWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_and anchor hu hv
      exact ⟨after, u &&& v, step, adm, by
        intro r
        rw [BitVec.getLsbD_and, vu r, vv r]
        simp [gateValue, GateOp.eval]⟩
    · simp at arity
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, 0, Or.inl rfl, Or.inr anchor, falseWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_or anchor hu hv
      exact ⟨after, u ||| v, step, adm, by
        intro r
        rw [BitVec.getLsbD_or, vu r, vv r]
        simp [gateValue, GateOp.eval]⟩
    · simp at arity

private theorem advance_covers (g : Gate) (available after : Finset Wire)
    (wires : Fin 36 → List Bool) (size : Nat) (lengths : ∀ i, (wires i).length = size)
    (covers : Covers available wires) (sub : available ⊆ after) (anchor : 0 ∈ after)
    (word : Wire) (adm : Available after word)
    (value : ∀ r : Fin 36, word.getLsbD r.val = gateValue g wires r) :
    Covers after (advance g wires) := by
  intro j
  by_cases earlier : j < size
  · obtain ⟨w, hw, vw⟩ := covers j
    refine ⟨w, hw.imp_right (fun member => sub member), ?_⟩
    intro r
    rw [vw r]
    simp [advance, List.getD_eq_getElem?_getD, List.getElem?_append, lengths, earlier]
  · by_cases current : j = size
    · subst j
      refine ⟨word, adm, ?_⟩
      intro r
      rw [value r]
      simp [advance, List.getD_eq_getElem?_getD, lengths]
    · refine ⟨0, Or.inr anchor, ?_⟩
      intro r
      have out : (advance g wires r).length ≤ j := by
        simp [advance, lengths]
        omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none out]

private theorem fold (gates : List Gate) (supported : ∀ g ∈ gates, Supported g)
    (available : Finset Wire) (anchor : 0 ∈ available) (wires : Fin 36 → List Bool)
    (size : Nat) (lengths : ∀ r, (wires r).length = size) (covers : Covers available wires)
    (output : Nat) (wanted : Wire) (nonfull : wanted ≠ full)
    (matchRows : ∀ r : Fin 36, wanted.getLsbD r.val = (gates.foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
      (wires r)).getD output false) :
    build ops wanted gates.length available := by
  induction gates generalizing available wires size with
  | nil =>
      obtain ⟨word, adm, val⟩ := covers output
      have eq : word = wanted := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        exact (val ⟨i, hi⟩).trans (matchRows ⟨i, hi⟩).symm
      subst word
      exact adm.resolve_left nonfull
  | cons g gates ih =>
      obtain ⟨after, word, step, adm, val⟩ := emit_gate g (supported g (by simp)) available anchor wires covers
      have sub := step_subset step
      have nextAnchor := sub anchor
      have next := ih (fun g hg => supported g (by simp [hg])) after nextAnchor (advance g wires)
        (size + 1) (fun r => by simp [advance, lengths])
        (advance_covers g available after wires size lengths covers sub nextAnchor word adm val)
        (by simpa only [List.foldl_cons, advance, gateValue] using matchRows)
      exact step_build step wanted gates.length next

private def left (r : Fin 36) : Fin 6 := ⟨r.val / 6, by have := r.isLt; omega⟩
private def right (r : Fin 36) : Fin 6 := ⟨r.val % 6, by omega⟩
private def row (r : Fin 36) : List Bool := oneEach (left r) (right r)

private theorem rows_cover : Covers initial row := by
  intro j
  by_cases inside : j < 12
  · let k : Fin 12 := ⟨j, inside⟩
    refine ⟨input k, Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
    change ∀ r : Fin 36, (input k).getLsbD r.val = (row r).getD k.val false
    clear_value k
    clear inside j
    fin_cases k <;> decide +kernel
  · refine ⟨0, Or.inr (Finset.mem_insert_self _ _), ?_⟩
    intro r
    have hl : (row r).length = 12 := by simp [row, oneEach]
    have late : (row r).length ≤ j := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none late]

def table (wanted : Wire) (i j : Fin 6) : Bool :=
  wanted.getLsbD (6 * i.val + j.val)

theorem build_of_representation (wanted : Wire) (nonfull : wanted ≠ full)
    (C : Circuit) (basis : Monotone2 C) (fits : Represents (table wanted) C) :
    build ops wanted C.size initial := by
  apply fold C.gates basis initial (Finset.mem_insert_self _ _) row 12
    (fun r => by simp [row, oneEach]) rows_cover C.output wanted nonfull
  intro r
  change wanted.getLsbD r.val = C.eval (row r)
  unfold row
  rw [fits]
  unfold table
  congr 1
  change r.val = 6 * (r.val / 6) + r.val % 6
  omega

end PhysicalMono124210

namespace Mono124567

open BuildSymmetry CircuitSupport FrontierChecker

abbrev Wire := BitVec 36

def goal : Wire := 18689634688

def raw : List Wire := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def initial : Finset Wire := raw.toFinset

def ops (a b : Wire) : Finset Wire :=
  ({a &&& b, a ||| b} : Finset Wire).filter (fun z => z ≠ 0 ∧ z ≠ 68719476735)

theorem legal {a b z : Wire} (h : z ∈ ops a b) :
    (z = a &&& b ∨ z = a ||| b) ∧ z ≠ 0 ∧ z ≠ 68719476735 := by
  simpa only [ops, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using h

theorem preserves_order {a b z : Wire} {p q : Nat} (h : z ∈ ops a b)
    (ha : a.getLsbD p ≤ a.getLsbD q) (hb : b.getLsbD p ≤ b.getLsbD q) :
    z.getLsbD p ≤ z.getLsbD q := by
  have mono : ∀ a b c d : Bool, a ≤ c → b ≤ d →
      (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide +kernel
  rcases (legal h).1 with rfl | rfl
  · simp only [BitVec.getLsbD_and]
    exact (mono _ _ _ _ ha hb).1
  · simp only [BitVec.getLsbD_or]
    exact (mono _ _ _ _ ha hb).2

theorem build_order {p q : Nat} {n : Nat} {s : Finset Wire}
    (h : build ops goal n s) (order : ∀ w ∈ s, w.getLsbD p ≤ w.getLsbD q) :
    goal.getLsbD p ≤ goal.getLsbD q := by
  induction n generalizing s with
  | zero => exact order goal h
  | succ n ih =>
    rcases h with smaller | ⟨a, a_mem, b, b_mem, _, z, valid, next⟩
    · exact ih smaller order
    · apply ih next
      intro w member
      rcases Finset.mem_insert.mp member with rfl | old
      · exact preserves_order valid (order a a_mem) (order b b_mem)
      · exact order w old

def rise (p q : Nat) (w : Wire) : Bool := w.getLsbD p && !w.getLsbD q

theorem rise_false {p q : Nat} {w : Wire} (h : rise p q w = false) :
    w.getLsbD p ≤ w.getLsbD q := by
  unfold rise at h
  cases hp : w.getLsbD p <;> cases hq : w.getLsbD q <;> simp_all

theorem no_used_of_cut (s : List Wire) (p q n : Nat)
    (ptrue : goal.getLsbD p = true) (qfalse : goal.getLsbD q = false)
    (noRise : s.all (fun w => !rise p q w) = true) :
    ¬ Used ops goal n s.toFinset := by
  intro used
  have ord : ∀ w ∈ s.toFinset, w.getLsbD p ≤ w.getLsbD q := by
    intro w wmem
    apply rise_false
    simpa only [Bool.not_eq_true'] using
      List.all_eq_true.mp noRise w (List.mem_toFinset.mp wmem)
  have impossible := build_order used.to_build ord
  rw [ptrue, qfalse] at impossible
  exact (by decide : ¬ true ≤ false) impossible

def children (n : Nat) (xs : List Wire) : List (List Wire) :=
  xs.flatMap fun a => xs.flatMap fun b =>
    if a.toNat < b.toNat then
      [a &&& b, a ||| b].flatMap fun z =>
        if z != 0 && z != 68719476735 && !xs.contains z then
          AnchorFrontier.keeps.filterMap fun (ka,kb) =>
            let ys := z :: AnchorFrontier.retainList xs a b ka kb
            if ys.length ≤ n + 1 then some ys else none
        else []
    else []

theorem candidate (xs : List Wire) (n : Nat) {a b z : Wire} {ka kb : Bool}
    (ha : a ∈ xs) (hb : b ∈ xs) (order : a.toNat < b.toNat)
    (choice : z ∈ [a &&& b, a ||| b]) (nz : z ≠ 0) (nf : z ≠ 68719476735)
    (fresh : z ∉ xs) (fits : (z :: AnchorFrontier.retainList xs a b ka kb).length ≤ n + 1) :
    z :: AnchorFrontier.retainList xs a b ka kb ∈ children n xs := by
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  have ok : (z != 0 && z != 68719476735 && !xs.contains z) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem,
      Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨⟨nz,nf⟩,fresh⟩
  simp only [order, ite_true]
  apply List.mem_flatMap.mpr
  refine ⟨z, choice, ?_⟩
  simp only [ok, ite_true]
  exact List.mem_filterMap.mpr ⟨(ka,kb),AnchorFrontier.pair_keeps ka kb, ite_eq_left fits⟩

theorem has_child (xs : List Wire) (nd : xs.Nodup) (n m : Nat) (nm : n ≤ m)
    (h : Used ops goal (n + 1) xs.toFinset) :
    ∃ ys ∈ children m xs, ys.Nodup ∧ Used ops goal n ys.toFinset := by
  generalize hs : xs.toFinset = s at h
  obtain ⟨after,a,b,z,ab,za,zb,permitted,live,rest,rfl⟩ := h
  let ka := decide (a ∈ after)
  let kb := decide (b ∈ after)
  let ys := z :: AnchorFrontier.retainList xs a b ka kb
  have memA : a ∈ xs := List.mem_toFinset.mp (by rw [hs]; simp [predecessor])
  have memB : b ∈ xs := List.mem_toFinset.mp (by rw [hs]; simp [predecessor])
  have fresh : z ∉ xs := fun h =>
    predecessor_excludes_new after a b z za zb (hs ▸ List.mem_toFinset.mpr h)
  have newND : ys.Nodup :=
    List.nodup_cons.mpr ⟨fun h => fresh (List.mem_of_mem_filter h), nd.filter _⟩
  have eq : ys.toFinset = after := by
    dsimp only [ys]
    rw [List.toFinset_cons, AnchorFrontier.retainList_set, hs]
    exact retained_from_predecessor after a b z ab za zb live
  have fits : ys.length ≤ m + 1 := by
    rw [← List.toFinset_card_of_nodup newND, eq]
    exact rest.card_le.trans (Nat.succ_le_succ nm)
  obtain ⟨choice,nz,nf⟩ := legal permitted
  have allowed : z ∈ [a &&& b,a ||| b] := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using choice
  refine ⟨ys,?_,newND,eq.symm ▸ rest⟩
  rcases lt_or_gt_of_ne (fun h => ab (BitVec.toNat_inj.mp h)) with toward | away
  · exact candidate xs m memA memB toward allowed nz nf fresh fits
  · have swapped := AnchorFrontier.retainList_swap xs a b ka kb
    change (z :: AnchorFrontier.retainList xs a b ka kb).length ≤ m + 1 at fits
    change z :: AnchorFrontier.retainList xs a b ka kb ∈ children m xs
    rw [swapped] at fits ⊢
    have allowedSwap : z ∈ [b &&& a,b ||| a] := by
      simpa only [BitVec.and_comm b a,BitVec.or_comm b a] using allowed
    exact candidate xs m memB memA away allowedSwap nz nf fresh fits

def belowMask (p : Nat) (xs : List Wire) : Wire :=
  xs.foldr (fun w acc => if w.getLsbD p then acc &&& w else acc) (~~~goal)

theorem belowMask_bit (p q : Nat) (x : List Wire) (h : (belowMask p x).getLsbD q = true) :
    (~~~goal).getLsbD q = true ∧ ∀ w ∈ x, w.getLsbD p ≤ w.getLsbD q := by
  induction x with
  | nil => exact ⟨h,by simp⟩
  | cons w x ih =>
    by_cases hw : w.getLsbD p = true
    · change ((if w.getLsbD p then belowMask p x &&& w else belowMask p x)).getLsbD q = true at h
      simp only [hw, ite_true, BitVec.getLsbD_and, Bool.and_eq_true] at h
      obtain ⟨hq,old⟩ := ih h.1
      refine ⟨hq, ?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl | rest
      · simp [hw,h.2]
      · exact old v rest
    · have off : w.getLsbD p = false := Bool.eq_false_iff.mpr hw
      change ((if w.getLsbD p then belowMask p x &&& w else belowMask p x)).getLsbD q = true at h
      simp only [off, Bool.false_eq_true, ite_false] at h
      obtain ⟨hq, old⟩ := ih h
      refine ⟨hq, ?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl | rest
      · simp [off]
      · exact old v rest

def viable (xs : List Wire) : Bool :=
  (List.range 36).all (fun p => !goal.getLsbD p || belowMask p xs == 0)

theorem viable_of_used {n : Nat} {xs : List Wire} (h : Used ops goal n xs.toFinset) :
    viable xs = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases pos : goal.getLsbD p = true
  · have eq : belowMask p xs = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro q hq
      have zeroWord : (0 : Wire) = 0#36 := by decide
      rw [zeroWord, BitVec.getLsbD_zero]
      by_contra ht
      have one : (belowMask p xs).getLsbD q = true := Bool.eq_true_of_not_eq_false ht
      obtain ⟨neg,ord⟩ := belowMask_bit p q xs one
      have z := build_order h.to_build (fun v mem => ord v (List.mem_toFinset.mp mem))
      have no : goal.getLsbD q = false := by
        simpa [BitVec.getLsbD_not,hq] using neg
      rw [pos,no] at z
      exact (by decide : ¬ true ≤ false) z
    simp [eq]
  · simp [Bool.eq_false_iff.mpr pos]

def accepts : Nat → List Wire → Bool
  | 0, xs => xs.contains goal
  | n+1, xs => xs.contains goal || (viable xs && (children n xs).any (accepts n))

theorem accepts_of_used {n m : Nat} (hm : n ≤ m) {xs : List Wire} (nd : xs.Nodup)
    (h : Used ops goal n xs.toFinset) : accepts m xs = true := by
  induction m generalizing n xs with
  | zero =>
    have zero : n = 0 := by omega
    subst n
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp h.to_build)
  | succ m ih =>
    cases n with
    | zero =>
      have mem : goal ∈ xs := List.mem_toFinset.mp h.to_build
      simp [accepts, mem]
    | succ n =>
      have le := Nat.le_of_succ_le_succ hm
      obtain ⟨child, present, hn, run⟩ := has_child xs nd n m le h
      simp only [accepts, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨viable_of_used h,List.any_eq_true.mpr ⟨child,present,ih le hn run⟩⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
theorem no_zero_used {n : Nat} {s : Finset Wire} (h : Used ops goal n s) : (0 : Wire) ∉ s := by
  induction n generalizing s with
  | zero =>
    change s = {goal} at h
    subst s
    decide +kernel
  | succ n ih =>
    obtain ⟨after,a,b,z,ab,za,zb,valid,_,rest,rfl⟩ := h
    have allowed := (legal valid).1
    have a0 : a ≠ 0 := by
      intro eq
      subst a
      rcases allowed with eq | eq
      · exact za (by simpa using eq)
      · exact zb (by simpa using eq)
    have b0 : b ≠ 0 := by
      intro eq
      subst b
      rcases allowed with eq | eq
      · exact zb (by simpa using eq)
      · exact za (by simpa using eq)
    intro hm
    simp only [predecessor, Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with ha | hb | ⟨_,mem⟩
    · exact a0 ha.symm
    · exact b0 hb.symm
    · exact ih rest mem

def required567 : List Wire := [4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 67645734912]
def optional567 : Finset Wire := {63, 34905131040}
def seeds567 : List (List Wire) := [[4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 67645734912], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 67645734912], [4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 67645734912]]
def reqIndex (j : Fin 10) : Fin 12 := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].getD j.val 0
def posCell (j : Fin 10) : Nat := [7, 12, 18, 24, 30, 12, 7, 8, 27, 16].getD j.val 0
def negCell (j : Fin 10) : Nat := [1, 0, 0, 0, 0, 14, 6, 6, 25, 14].getD j.val 0

theorem initial_seeds {n : Nat} {s : Finset Wire} (h : Used ops goal n s) (hn : n ≤ 10)
    (inside : s ⊆ PhysicalMono124210.initial) : ∃ xs ∈ seeds567, xs.toFinset = s := by
  have pairs : ∀ j : Fin 10, goal.getLsbD (posCell j) = true ∧ goal.getLsbD (negCell j) = false ∧
      ∀ i : Fin 12, PhysicalMono124210.input i ≠ PhysicalMono124210.input (reqIndex j) →
        (PhysicalMono124210.input i).getLsbD (posCell j) ≤ (PhysicalMono124210.input i).getLsbD (negCell j) := by decide +kernel
  have force : ∀ j : Fin 10, PhysicalMono124210.input (reqIndex j) ∈ s := by
    intro j
    by_contra absent
    have order := build_order h.to_build (p := posCell j) (q := negCell j) (fun v mem => by
      obtain eq | rv := Finset.mem_insert.mp (inside mem)
      · exact False.elim (no_zero_used h (eq ▸ mem))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rv
        exact (pairs j).2.2 i (fun e => absent (e ▸ mem)))
    rw [(pairs j).1,(pairs j).2.1] at order
    exact (by decide : ¬ true ≤ false) order
  have required : required567.toFinset ⊆ s := by
    rw [show required567.toFinset = Finset.univ.image (fun j : Fin 10 => PhysicalMono124210.input (reqIndex j)) from by decide +kernel]
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact force j
  have subset : s \ required567.toFinset ⊆ optional567 := by
    intro v hv
    obtain ⟨mem,notReq⟩ := Finset.mem_sdiff.mp hv
    have union : PhysicalMono124210.initial = insert 0 (required567.toFinset ∪ optional567) := by decide +kernel
    have pos := inside mem
    rw [union,Finset.mem_insert,Finset.mem_union] at pos
    rcases pos with rfl | hr | hopt
    · exact False.elim (no_zero_used h mem)
    · exact False.elim (notReq hr)
    · exact hopt
  have few : (s \ required567.toFinset).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset required,show required567.toFinset.card = 10 from by decide]
    have := h.card_le
    omega
  have finite : ∀ t ∈ optional567.powerset, t.card ≤ 1 → required567.toFinset ∪ t ∈ seeds567.map List.toFinset := by decide +kernel
  have seed := finite _ (Finset.mem_powerset.mpr subset) few
  obtain ⟨xs,mem,eq⟩ := List.mem_map.mp seed
  exact ⟨xs,mem,eq.trans (Finset.union_sdiff_of_subset required)⟩

theorem physical_seeds (C : Circuit) (basis : Monotone2 C)
    (fits : Represents (fun i j : Fin 6 => (18689634688 : Nat).testBit (6*i.val+j.val)) C)
    (bound : C.size ≤ 10) : ∃ k ≤ 10, ∃ xs ∈ seeds567, Used ops goal k xs.toFinset := by
  have built : BuildSymmetry.build ops goal C.size PhysicalMono124210.initial := by
    apply PhysicalMono124210.build_of_representation goal (by decide) C basis
    intro i j
    rw [fits]
    have bounded : 6*i.val+j.val < 36 := by omega
    simp only [PhysicalMono124210.table, goal, show (18689634688 : Wire) = BitVec.ofNat 36 18689634688 from rfl,
      BitVec.getLsbD_ofNat, bounded, decide_true, Bool.true_and]
  obtain ⟨n, hn, s, sub, h⟩ := CircuitSupport.extract_used _ _ _ _ built
  obtain ⟨xs,hm,eq⟩ := initial_seeds h (hn.trans bound) sub
  exact ⟨n,hn.trans bound,xs,hm,eq ▸ h⟩

end Mono124567
end FrontierBase

namespace FrontierBase
namespace AnchorMini567

open FrontierChecker
private abbrev Wire := BitVec 9

def retainList (xs : List Wire) (a b : Wire) (keepA keepB : Bool) : List Wire :=
  xs.filter (fun w => (keepA || w != a) && (keepB || w != b))

theorem retainList_set (xs : List Wire) (a b : Wire) (keepA keepB : Bool) :
    (retainList xs a b keepA keepB).toFinset = retained xs.toFinset a b keepA keepB := by
  cases keepA <;> cases keepB <;>
    ext w <;> simp [retainList, retained, and_comm, and_left_comm, and_assoc]

theorem retainList_swap (xs : List Wire) (a b : Wire) (keepA keepB : Bool) :
    retainList xs a b keepA keepB = retainList xs b a keepB keepA := by
  simp only [retainList, Bool.and_comm]

def keeps : List (Bool × Bool) :=
  [(false, false), (true, false), (false, true), (true, true)]

theorem pair_keeps (a b : Bool) : (a, b) ∈ keeps := by
  cases a <;> cases b <;> decide

end AnchorMini567
namespace Mini567

open BuildSymmetry CircuitSupport FrontierChecker

abbrev Wire := BitVec 9

def goal : Wire := 234

def raw : List Wire := [7, 56, 448, 73, 146, 292]

def initial : Finset Wire := raw.toFinset

def ops (a b : Wire) : Finset Wire :=
  ({a &&& b, a ||| b} : Finset Wire).filter (fun z => z ≠ 0 ∧ z ≠ 511)

theorem legal {a b z : Wire} (h : z ∈ ops a b) :
    (z = a &&& b ∨ z = a ||| b) ∧ z ≠ 0 ∧ z ≠ 511 := by
  simpa only [ops, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using h

theorem preserves_order {a b z : Wire} {p q : Nat} (h : z ∈ ops a b)
    (ha : a.getLsbD p ≤ a.getLsbD q) (hb : b.getLsbD p ≤ b.getLsbD q) :
    z.getLsbD p ≤ z.getLsbD q := by
  have mono : ∀ a b c d : Bool, a ≤ c → b ≤ d →
      (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide +kernel
  rcases (legal h).1 with rfl | rfl
  · simp only [BitVec.getLsbD_and]
    exact (mono _ _ _ _ ha hb).1
  · simp only [BitVec.getLsbD_or]
    exact (mono _ _ _ _ ha hb).2

theorem build_order {p q : Nat} {n : Nat} {s : Finset Wire}
    (h : build ops goal n s) (order : ∀ w ∈ s, w.getLsbD p ≤ w.getLsbD q) :
    goal.getLsbD p ≤ goal.getLsbD q := by
  induction n generalizing s with
  | zero => exact order goal h
  | succ n ih =>
    rcases h with smaller | ⟨a, a_mem, b, b_mem, _, z, valid, next⟩
    · exact ih smaller order
    · apply ih next
      intro w member
      rcases Finset.mem_insert.mp member with rfl | old
      · exact preserves_order valid (order a a_mem) (order b b_mem)
      · exact order w old

def rise (p q : Nat) (w : Wire) : Bool := w.getLsbD p && !w.getLsbD q

theorem rise_false {p q : Nat} {w : Wire} (h : rise p q w = false) :
    w.getLsbD p ≤ w.getLsbD q := by
  unfold rise at h
  cases hp : w.getLsbD p <;> cases hq : w.getLsbD q <;> simp_all

theorem no_used_of_cut (s : List Wire) (p q n : Nat)
    (ptrue : goal.getLsbD p = true) (qfalse : goal.getLsbD q = false)
    (noRise : s.all (fun w => !rise p q w) = true) :
    ¬ Used ops goal n s.toFinset := by
  intro used
  have ord : ∀ w ∈ s.toFinset, w.getLsbD p ≤ w.getLsbD q := by
    intro w wmem
    apply rise_false
    simpa only [Bool.not_eq_true'] using
      List.all_eq_true.mp noRise w (List.mem_toFinset.mp wmem)
  have impossible := build_order used.to_build ord
  rw [ptrue, qfalse] at impossible
  exact (by decide : ¬ true ≤ false) impossible

def children (n : Nat) (xs : List Wire) : List (List Wire) :=
  xs.flatMap fun a => xs.flatMap fun b =>
    if a.toNat < b.toNat then
      [a &&& b, a ||| b].flatMap fun z =>
        if z != 0 && z != 511 && !xs.contains z then
          AnchorMini567.keeps.filterMap fun (ka,kb) =>
            let ys := z :: AnchorMini567.retainList xs a b ka kb
            if ys.length ≤ n + 1 then some ys else none
        else []
    else []

theorem candidate (xs : List Wire) (n : Nat) {a b z : Wire} {ka kb : Bool}
    (ha : a ∈ xs) (hb : b ∈ xs) (order : a.toNat < b.toNat)
    (choice : z ∈ [a &&& b, a ||| b]) (nz : z ≠ 0) (nf : z ≠ 511)
    (fresh : z ∉ xs) (fits : (z :: AnchorMini567.retainList xs a b ka kb).length ≤ n + 1) :
    z :: AnchorMini567.retainList xs a b ka kb ∈ children n xs := by
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  have ok : (z != 0 && z != 511 && !xs.contains z) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem,
      Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨⟨nz,nf⟩,fresh⟩
  simp only [order, ite_true]
  apply List.mem_flatMap.mpr
  refine ⟨z, choice, ?_⟩
  simp only [ok, ite_true]
  exact List.mem_filterMap.mpr ⟨(ka,kb),AnchorMini567.pair_keeps ka kb, ite_eq_left fits⟩

theorem has_child (xs : List Wire) (nd : xs.Nodup) (n m : Nat) (nm : n ≤ m)
    (h : Used ops goal (n + 1) xs.toFinset) :
    ∃ ys ∈ children m xs, ys.Nodup ∧ Used ops goal n ys.toFinset := by
  generalize hs : xs.toFinset = s at h
  obtain ⟨after,a,b,z,ab,za,zb,permitted,live,rest,rfl⟩ := h
  let ka := decide (a ∈ after)
  let kb := decide (b ∈ after)
  let ys := z :: AnchorMini567.retainList xs a b ka kb
  have memA : a ∈ xs := List.mem_toFinset.mp (by rw [hs]; simp [predecessor])
  have memB : b ∈ xs := List.mem_toFinset.mp (by rw [hs]; simp [predecessor])
  have fresh : z ∉ xs := fun h =>
    predecessor_excludes_new after a b z za zb (hs ▸ List.mem_toFinset.mpr h)
  have newND : ys.Nodup :=
    List.nodup_cons.mpr ⟨fun h => fresh (List.mem_of_mem_filter h), nd.filter _⟩
  have eq : ys.toFinset = after := by
    dsimp only [ys]
    rw [List.toFinset_cons, AnchorMini567.retainList_set, hs]
    exact retained_from_predecessor after a b z ab za zb live
  have fits : ys.length ≤ m + 1 := by
    rw [← List.toFinset_card_of_nodup newND, eq]
    exact rest.card_le.trans (Nat.succ_le_succ nm)
  obtain ⟨choice,nz,nf⟩ := legal permitted
  have allowed : z ∈ [a &&& b,a ||| b] := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using choice
  refine ⟨ys,?_,newND,eq.symm ▸ rest⟩
  rcases lt_or_gt_of_ne (fun h => ab (BitVec.toNat_inj.mp h)) with toward | away
  · exact candidate xs m memA memB toward allowed nz nf fresh fits
  · have swapped := AnchorMini567.retainList_swap xs a b ka kb
    change (z :: AnchorMini567.retainList xs a b ka kb).length ≤ m + 1 at fits
    change z :: AnchorMini567.retainList xs a b ka kb ∈ children m xs
    rw [swapped] at fits ⊢
    have allowedSwap : z ∈ [b &&& a,b ||| a] := by
      simpa only [BitVec.and_comm b a,BitVec.or_comm b a] using allowed
    exact candidate xs m memB memA away allowedSwap nz nf fresh fits

def belowMask (p : Nat) (xs : List Wire) : Wire :=
  xs.foldr (fun w acc => if w.getLsbD p then acc &&& w else acc) (~~~goal)

theorem belowMask_bit (p q : Nat) (x : List Wire) (h : (belowMask p x).getLsbD q = true) :
    (~~~goal).getLsbD q = true ∧ ∀ w ∈ x, w.getLsbD p ≤ w.getLsbD q := by
  induction x with
  | nil => exact ⟨h,by simp⟩
  | cons w x ih =>
    by_cases hw : w.getLsbD p = true
    · change ((if w.getLsbD p then belowMask p x &&& w else belowMask p x)).getLsbD q = true at h
      simp only [hw, ite_true, BitVec.getLsbD_and, Bool.and_eq_true] at h
      obtain ⟨hq,old⟩ := ih h.1
      refine ⟨hq, ?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl | rest
      · simp [hw,h.2]
      · exact old v rest
    · have off : w.getLsbD p = false := Bool.eq_false_iff.mpr hw
      change ((if w.getLsbD p then belowMask p x &&& w else belowMask p x)).getLsbD q = true at h
      simp only [off, Bool.false_eq_true, ite_false] at h
      obtain ⟨hq, old⟩ := ih h
      refine ⟨hq, ?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl | rest
      · simp [off]
      · exact old v rest

def viable (xs : List Wire) : Bool :=
  (List.range 9).all (fun p => !goal.getLsbD p || belowMask p xs == 0)

theorem viable_of_used {n : Nat} {xs : List Wire} (h : Used ops goal n xs.toFinset) :
    viable xs = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases pos : goal.getLsbD p = true
  · have eq : belowMask p xs = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro q hq
      have zeroWord : (0 : Wire) = 0#9 := by decide
      rw [zeroWord, BitVec.getLsbD_zero]
      by_contra ht
      have one : (belowMask p xs).getLsbD q = true := Bool.eq_true_of_not_eq_false ht
      obtain ⟨neg,ord⟩ := belowMask_bit p q xs one
      have z := build_order h.to_build (fun v mem => ord v (List.mem_toFinset.mp mem))
      have no : goal.getLsbD q = false := by
        simpa [BitVec.getLsbD_not,hq] using neg
      rw [pos,no] at z
      exact (by decide : ¬ true ≤ false) z
    simp [eq]
  · simp [Bool.eq_false_iff.mpr pos]

def accepts : Nat → List Wire → Bool
  | 0, xs => xs.contains goal
  | n+1, xs => xs.contains goal || (viable xs && (children n xs).any (accepts n))

theorem accepts_of_used {n m : Nat} (hm : n ≤ m) {xs : List Wire} (nd : xs.Nodup)
    (h : Used ops goal n xs.toFinset) : accepts m xs = true := by
  induction m generalizing n xs with
  | zero =>
    have zero : n = 0 := by omega
    subst n
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp h.to_build)
  | succ m ih =>
    cases n with
    | zero =>
      have mem : goal ∈ xs := List.mem_toFinset.mp h.to_build
      simp [accepts, mem]
    | succ n =>
      have le := Nat.le_of_succ_le_succ hm
      obtain ⟨child, present, hn, run⟩ := has_child xs nd n m le h
      simp only [accepts, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨viable_of_used h,List.any_eq_true.mpr ⟨child,present,ih le hn run⟩⟩

def pp (i : Fin 6) : Nat := [1, 3, 6, 3, 1, 5].getD i.val 0
def qq (i : Fin 6) : Nat := [4, 0, 0, 4, 0, 4].getD i.val 0
def rawAt (i : Fin 6) : Wire := raw.getD i.val 0
set_option maxHeartbeats 0 in
theorem exactInputs {s : Finset Wire} {n : Nat} (sub : s ⊆ raw.toFinset) (h : Used ops goal n s) : s = raw.toFinset := by
  have pairs : ∀ i : Fin 6, goal.getLsbD (pp i) = true ∧ goal.getLsbD (qq i) = false ∧
      ∀ w ∈ raw, w ≠ rawAt i → w.getLsbD (pp i) ≤ w.getLsbD (qq i) := by decide +kernel
  apply Finset.Subset.antisymm sub
  rw [show raw.toFinset = Finset.univ.image rawAt from by decide]
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  by_contra absent
  have inc := build_order h.to_build (p := pp i) (q := qq i) (fun w hw =>
    (pairs i).2.2 w (List.mem_toFinset.mp (sub hw)) (fun e => absent (e ▸ hw)))
  rw [(pairs i).1,(pairs i).2.1] at inc
  exact (by decide : ¬ true ≤ false) inc

theorem noBuild_of_check (checked : accepts 6 raw = false) : ¬ BuildSymmetry.build PhysicalMono124210.ops goal 6 raw.toFinset := by
  intro h
  obtain ⟨k,le,s,sub,used⟩ := extract_used _ _ _ _ h
  have u : Used ops goal k s := used
  have eq := exactInputs sub u
  subst s
  have yes := accepts_of_used le (by decide : raw.Nodup) u
  rw [checked] at yes
  contradiction
end Mini567
end FrontierBase

namespace FrontierBase.Mini567
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked6 : accepts 6 raw = false := by decide +kernel
end FrontierBase.Mini567

namespace FrontierBase.Lift567
open BuildSymmetry CircuitSupport
private abbrev Good {w : Nat} (x : BitVec w) : Prop :=
  x ≠ 0 ∧ x ≠ BitVec.allOnes w

private def kept {u v : Nat} (f : BitVec u → BitVec v) (s : Finset (BitVec u)) :
    Finset (BitVec v) := (s.image f).filter Good

private def lost {u v : Nat} (f : BitVec u → BitVec v) (s : Finset (BitVec u)) :
    Finset (BitVec u) := s.filter fun x => f x = 0

private theorem kept_mem {u v : Nat} {f : BitVec u → BitVec v}
    {s : Finset (BitVec u)} {x : BitVec u} (member : x ∈ s) (good : Good (f x)) :
    f x ∈ kept f s :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ member, good⟩

private theorem after_to_before {u v : Nat} {f : BitVec u → BitVec v}
    (after : Finset (BitVec u)) (a b z : BitVec u)
    (produced : Good (f z) → f z ∈ kept f (predecessor after a b z)) :
    kept f after ⊆ kept f (predecessor after a b z) := by
  intro w hw
  obtain ⟨himage, good⟩ := Finset.mem_filter.mp hw
  obtain ⟨original, present, rfl⟩ := Finset.mem_image.mp himage
  by_cases eq : original = z
  · subst original
    exact produced good
  · apply kept_mem _ good
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,present⟩))

private theorem after_with_new {u v : Nat} {f : BitVec u → BitVec v}
    (after : Finset (BitVec u)) (a b z : BitVec u) :
    kept f after ⊆ insert (f z) (kept f (predecessor after a b z)) := by
  intro w hw
  obtain ⟨himage, good⟩ := Finset.mem_filter.mp hw
  obtain ⟨original, present, rfl⟩ := Finset.mem_image.mp himage
  by_cases eq : original = z
  · subst original
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    exact kept_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,present⟩))) good

private theorem proj_cases {v : Nat} {a b z : BitVec v}
    (rel : z = a &&& b ∨ z = a ||| b)
    (skip : ¬ (Good a ∧ Good b ∧ a ≠ b ∧ Good z))
    (nz : Good z) : z = a ∨ z = b := by
  by_cases aa : Good a
  · by_cases bb : Good b
    · have eq : a = b := by
        by_contra diff
        exact skip ⟨aa,bb,diff,nz⟩
      subst b
      rcases rel with h | h
      · exact Or.inl (h.trans BitVec.and_self)
      · exact Or.inr (h.trans BitVec.or_self)
    · have bad : b = 0 ∨ b = BitVec.allOnes v := by
        by_contra h
        exact h (Or.inl (by
          by_contra b0
          exact bb ⟨b0,fun bf => h (Or.inr bf)⟩))
      rcases bad with rfl | rfl
      · rcases rel with h | h
        · exact False.elim (nz.1 (h.trans BitVec.and_zero))
        · exact Or.inl (h.trans BitVec.or_zero)
      · rcases rel with h | h
        · exact Or.inl (h.trans BitVec.and_allOnes)
        · exact False.elim (nz.2 (h.trans BitVec.or_allOnes))
  · have bad : a = 0 ∨ a = BitVec.allOnes v := by
      by_contra h
      exact h (Or.inl (by
        by_contra a0
        exact aa ⟨a0,fun af => h (Or.inr af)⟩))
    rcases bad with rfl | rfl
    · rcases rel with h | h
      · exact False.elim (nz.1 (h.trans BitVec.zero_and))
      · exact Or.inr (h.trans BitVec.zero_or)
    · rcases rel with h | h
      · exact Or.inr (h.trans BitVec.allOnes_and)
      · exact False.elim (nz.2 (h.trans BitVec.allOnes_or))

private theorem lost_allowed {u v : Nat} {f : BitVec u → BitVec v}
    {after : Finset (BitVec u)} {a b z : BitVec u}
    (notA : f a ≠ 0) (notB : f b ≠ 0) :
    (lost f (predecessor after a b z)).card ≤ (lost f after).card := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hw
  apply Finset.mem_filter.mpr
  refine ⟨?_,eq⟩
  rcases Finset.mem_insert.mp mem with rfl | mem
  · exact False.elim (notA eq)
  rcases Finset.mem_insert.mp mem with rfl | mem
  · exact False.elim (notB eq)
  · exact (Finset.mem_erase.mp mem).2

private theorem lost_bound {u v : Nat} {f : BitVec u → BitVec v}
    {after : Finset (BitVec u)} {a b z : BitVec u}
    (consumed : z ∈ after) (zeroResult : f a = 0 → f b = 0 → f z = 0) :
    (lost f (predecessor after a b z)).card ≤ (lost f after).card + 1 := by
  classical
  by_cases az : f a = 0
  · by_cases bz : f b = 0
    · have zz := zeroResult az bz
      have contain : lost f (predecessor after a b z) ⊆
          insert a (insert b ((lost f after).erase z)) := by
        intro w mem
        obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · obtain ⟨ne, prior⟩ := Finset.mem_erase.mp old
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨prior,eq⟩⟩))
      have c₀ := Finset.card_le_card contain
      have c₁ := Finset.card_insert_le (s := insert b ((lost f after).erase z)) (a := a)
      have c₂ := Finset.card_insert_le (s := (lost f after).erase z) (a := b)
      have c₃ : ((lost f after).erase z).card + 1 = (lost f after).card :=
        Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨consumed,zz⟩ : z ∈ lost f after)
      omega
    · have sub : lost f (predecessor after a b z) ⊆ insert a (lost f after) := by
        intro w mem
        obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp old with rfl | old
        · exact False.elim (bz eq)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp old).2,eq⟩)
      exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  · have sub : lost f (predecessor after a b z) ⊆ insert b (lost f after) := by
      intro w mem
      obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
      rcases Finset.mem_insert.mp old with rfl | old
      · exact False.elim (az eq)
      rcases Finset.mem_insert.mp old with rfl | old
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp old).2,eq⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem project_used {u v : Nat} (f : BitVec u → BitVec v)
    (fAnd : ∀ a b, f (a &&& b) = f a &&& f b)
    (fOr : ∀ a b, f (a ||| b) = f a ||| f b)
    {g : BitVec u} (good : Good (f g)) {n : Nat} {s : Finset (BitVec u)}
    (used : Used PhysicalMono124210.ops g n s) :
    ∃ k, k + (lost f s).card ≤ n ∧
      build PhysicalMono124210.ops (f g) k (kept f s) := by
  induction n generalizing s with
  | zero =>
    change s = {g} at used
    subst s
    have empty : lost f ({g} : Finset (BitVec u)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨mem, h0⟩ := Finset.mem_filter.mp hw
      have eq := Finset.mem_singleton.mp mem
      exact good.1 (eq ▸ h0)
    exact ⟨0, by rw [empty]; simp, kept_mem (Finset.mem_singleton_self _) good⟩
  | succ n ih =>
    obtain ⟨after,a,b,z,ab,za,zb,valid,consumed,rest,rfl⟩ := used
    obtain ⟨k, size, derivation⟩ := ih rest
    have rel : f z = f a &&& f b ∨ f z = f a ||| f b := by
      have first := (Finset.mem_filter.mp valid).1
      rcases Finset.mem_insert.mp first with eq| eq
      · exact Or.inl (by rw [eq,fAnd])
      · exact Or.inr (by rw [Finset.mem_singleton.mp eq,fOr])
    by_cases charge : Good (f a) ∧ Good (f b) ∧ f a ≠ f b ∧ Good (f z)
    · obtain ⟨ag,bg,neq,zg⟩ := charge
      have count := lost_allowed (after := after) (z := z) ag.1 bg.1
      refine ⟨k+1, by omega, Or.inr ⟨f a,?_,f b,?_,neq,f z,?_,?_⟩⟩
      · exact kept_mem (Finset.mem_insert_self _ _) ag
      · exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) bg
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_insert.mpr (rel.imp_right Finset.mem_singleton.mpr),zg⟩
      · exact build_more_inputs _ _ _ (after_with_new after a b z) derivation
    · have count : (lost f (predecessor after a b z)).card ≤ (lost f after).card + 1 := by
        apply lost_bound consumed
        intro az bz
        rcases rel with r|r
        · rw [r,az,bz]
          exact BitVec.zero_and
        · rw [r,az,bz]
          exact BitVec.zero_or
      refine ⟨k, by omega, build_more_inputs _ _ _ (after_to_before after a b z ?_) derivation⟩
      intro nz
      rcases proj_cases rel charge nz with eq|eq
      · rw [eq] at nz ⊢
        exact kept_mem (Finset.mem_insert_self _ _) nz
      · rw [eq] at nz ⊢
        exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) nz

private def chart (i : Fin 9) : Fin 36 := Fin.ofNat 36 (([6, 7, 9, 24, 25, 27, 12, 13, 15] : List Nat).getD i.val 0)
private def pack (v : BitVec 36) := PackedPairCover.packBy chart v
private theorem pack_and (a b : BitVec 36) : pack (a &&& b) = pack a &&& pack b := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  let j : Fin 9 := ⟨n,hn⟩
  change (pack (a &&& b)).getLsbD j.val = (pack a &&& pack b).getLsbD j.val
  simp only [pack,PackedPairCover.packBy_get,BitVec.getLsbD_and]
private theorem pack_or (a b : BitVec 36) : pack (a ||| b) = pack a ||| pack b := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  let j : Fin 9 := ⟨n,hn⟩
  change (pack (a ||| b)).getLsbD j.val = (pack a ||| pack b).getLsbD j.val
  simp only [pack,PackedPairCover.packBy_get,BitVec.getLsbD_or]

theorem lowerFromSmall (small : ¬ build PhysicalMono124210.ops Mini567.goal 6 Mini567.raw.toFinset)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (he : PEqualNP.Represents.Represents (fun i j : Fin 6 => (18689634688 : Nat).testBit (6*i.val+j.val)) C) : 11 ≤ C.size := by
  by_contra! hsize
  obtain ⟨k,hk,xs,mem,used⟩ := Mono124567.physical_seeds C hm he (by omega)
  have exactGoal : pack Mono124567.goal = Mini567.goal := by decide +kernel
  have good : Good (pack Mono124567.goal) := by rw [exactGoal]; decide
  have terms : ∀ xs ∈ Mono124567.seeds567, 4 ≤ (lost pack xs.toFinset).card ∧ kept pack xs.toFinset ⊆ Mini567.raw.toFinset := by decide +kernel
  have ⟨m,hm0,builds⟩ := project_used pack pack_and pack_or good used
  rw [exactGoal] at builds
  obtain ⟨loss,inc⟩ := terms xs mem
  exact small (NormalizeCircuits.build_more_fuel _ _ _ (by omega) (build_more_inputs _ _ _ inc builds))
end FrontierBase.Lift567

namespace ValueUpper567
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def gates : List Gate := [
  ⟨.or,[1,6]⟩,
  ⟨.or,[2,8]⟩,
  ⟨.or,[2,9]⟩,
  ⟨.or,[4,7]⟩,
  ⟨.or,[12,10]⟩,
  ⟨.or,[15,13]⟩,
  ⟨.and,[15,14]⟩,
  ⟨.or,[3,18]⟩,
  ⟨.or,[17,5]⟩,
  ⟨.and,[16,20]⟩,
  ⟨.or,[19,21]⟩]

def witness : Circuit := ⟨gates,22⟩

theorem upper : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) =>
      Nat.testBit 18689634688 (6 * i.val + j.val)) C := by
  refine ⟨witness,?_,?_,by decide,?_⟩
  · simp [Monotone2,witness,gates]
  · intro j hj
    change j < 11 at hj
    interval_cases j <;> simp [gateAt,witness,gates,List.getD]
  · decide +kernel

end ValueUpper567

end PEqualNP.Outside.V_meta_124567__k11

theorem PEqualNP.Outside.V_meta_124567__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18689634688 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18689634688 (6 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124567__k11.ValueUpper567.upper, ?_⟩
  intro C hm _ he
  exact PEqualNP.Outside.V_meta_124567__k11.FrontierBase.Lift567.lowerFromSmall (PEqualNP.Outside.V_meta_124567__k11.FrontierBase.Mini567.noBuild_of_check PEqualNP.Outside.V_meta_124567__k11.FrontierBase.Mini567.checked6) C hm he
