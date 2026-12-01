import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.V_meta_124143__k13

namespace Prior

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

theorem build_mono {ops : α → α → Finset α} {goal : α} {k : ℕ} {s t : Finset α}
    (hsub : s ⊆ t) (h : build ops goal k s) : build ops goal k t := by
  induction k generalizing s t with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩

def liveChain (ops : α → α → Finset α) (goal : α) : List (α × α × α) → Finset α → Prop
  | [], s => s = {goal}
  | (a, b, z) :: gs, s =>
    a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ ops a b ∧ z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ liveChain ops goal gs (insert z rest)

theorem compress_chain {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ ∃ s ⊆ available, liveChain ops goal gs s := by
  induction k generalizing available with
  | zero =>
    exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨gs, hlen, s, hs, hrun⟩ := ih skip
      exact ⟨gs, Nat.le_succ_of_le hlen, s, hs, hrun⟩
    · obtain ⟨gs, hlen, t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨gs, Nat.le_succ_of_le hlen, t, sub, hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨(a, b, z) :: gs, Nat.succ_le_succ hlen, s, hs,
          by simp [s], by simp [s], hab, hz, fun h => hzout (hs h), rest, rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem chain_to_build {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : build ops goal gs.length s := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [build, h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, _, rest, hs, tail⟩
    refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ (ih tail)⟩
    intro u hu
    rw [hs]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

theorem chain_card {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : s.card ≤ gs.length + 1 := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, _, hout, rest, rfl, tail⟩
    have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
    have htail := ih tail
    rw [Finset.card_insert_of_notMem hzrest] at htail
    have h₁ := Finset.card_insert_le a (insert b rest)
    have h₂ := Finset.card_insert_le b rest
    simp only [List.length_cons]
    omega

theorem chain_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {gs : List (α × α × α)} {s : Finset α} (h : liveChain ops goal gs s) : ∃ w ∈ s, D w := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, _, hz, _, rest, rfl, tail⟩
    obtain ⟨w, hw, hD⟩ := ih tail
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops a b w hz hD with h | h
      · exact ⟨a, ha, h⟩
      · exact ⟨b, hb, h⟩
    · exact ⟨w, by simp [hw], hD⟩

theorem swap_two {ops : α → α → Finset α} {goal : α}
    {g₁ g₂ : α × α × α} {gs : List (α × α × α)} {s₀ : Finset α}
    (h : liveChain ops goal (g₁ :: g₂ :: gs) s₀)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (g₂ :: g₁ :: gs) s₀ ∨ build ops goal (gs.length + 1) s₀ := by
  rcases g₁ with ⟨a₁, b₁, z₁⟩
  rcases g₂ with ⟨a₂, b₂, z₂⟩
  rcases h with ⟨ha₁, hb₁, hab₁, hz₁, hout₁, rest₁, hs₀,
                 ha₂, hb₂, hab₂, hz₂, hout₂, rest₂, hs₁, tail⟩
  dsimp only at h1 h2
  have hz₁_r₂ : z₁ ∈ rest₂ := by
    have hm : z₁ ∈ insert a₂ (insert b₂ rest₂) := hs₁ ▸ Finset.mem_insert_self z₁ rest₁
    rcases Finset.mem_insert.mp hm with h | hm
    · exact absurd h.symm h1
    · rcases Finset.mem_insert.mp hm with h | hm
      · exact absurd h.symm h2
      · exact hm
  let core := rest₂.erase z₁
  have hcore_eq : insert z₁ core = rest₂ := Finset.insert_erase hz₁_r₂
  have hz₁_core : z₁ ∉ core := Finset.notMem_erase z₁ rest₂
  have hz₁_r₁ : z₁ ∉ rest₁ := fun hm => hout₁ (hs₀ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hr₁ : rest₁ = insert a₂ (insert b₂ core) := by
    ext u
    by_cases hu : u = z₁
    · subst hu
      simp [hz₁_r₁, h1.symm, h2.symm, hz₁_core]
    · have hmem : u ∈ insert z₁ rest₁ ↔ u ∈ insert a₂ (insert b₂ (insert z₁ core)) := by
        rw [hcore_eq, hs₁]
      simp [hu] at hmem
      simpa using hmem
  by_cases hz₂_s₀ : z₂ ∈ s₀
  · right
    refine Or.inr ⟨a₁, ha₁, b₁, hb₁, hab₁, z₁, hz₁, build_mono ?_ (chain_to_build tail)⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_of_mem hz₂_s₀
    · rw [← hcore_eq] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u s₀
      · rw [hs₀, hr₁]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))))
  · left
    have hs₀' : s₀ = insert a₂ (insert b₂ (insert a₁ (insert b₁ core))) := by
      rw [hs₀, hr₁]
      ext u; simp [or_left_comm]
    have ha₂_s₀ : a₂ ∈ s₀ := by rw [hs₀']; simp
    have hb₂_s₀ : b₂ ∈ s₀ := by rw [hs₀']; simp
    have hz₁_ne_z₂ : z₁ ≠ z₂ := fun heq => hout₂ (heq ▸ Finset.mem_insert_self z₁ rest₁)
    have hs₁' : insert z₂ (insert a₁ (insert b₁ core)) = insert a₁ (insert b₁ (insert z₂ core)) := by
      ext u; simp [or_left_comm]
    have hz₁_out' : z₁ ∉ insert z₂ (insert a₁ (insert b₁ core)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | hm
      · exact hz₁_ne_z₂ h
      · exact hout₁ (hs₀' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    refine ⟨ha₂_s₀, hb₂_s₀, hab₂, hz₂, hz₂_s₀, insert a₁ (insert b₁ core), hs₀',
            by rw [hs₁']; simp, by rw [hs₁']; simp, hab₁, hz₁, hz₁_out', insert z₂ core, hs₁', ?_⟩
    have hs₂' : insert z₁ (insert z₂ core) = insert z₂ rest₂ := by
      rw [← hcore_eq, Finset.insert_comm]
    simpa only [hs₂'] using tail

def chainOrd (key : α → ℕ) : ℕ → List (α × α × α) → Prop
  | _, [] => True
  | last, (a, b, z) :: gs =>
    (key a = last ∨ key b = last ∨ last ≤ key z) ∧ chainOrd key (key z) gs

def invCount (key : α → ℕ) : List (α × α × α) → ℕ
  | [] => 0
  | g :: gs => (gs.filter (fun h => decide (key h.2.2 < key g.2.2))).length + invCount key gs

theorem invCount_swap_lt (key : α → ℕ) (pre suf : List (α × α × α)) (g₁ g₂ : α × α × α)
    (hlt : key g₂.2.2 < key g₁.2.2) :
    invCount key (pre ++ g₂ :: g₁ :: suf) < invCount key (pre ++ g₁ :: g₂ :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, invCount, List.filter_cons]
    have h1 : decide (key g₂.2.2 < key g₁.2.2) = true := decide_eq_true hlt
    have h2 : decide (key g₁.2.2 < key g₂.2.2) = false := decide_eq_false (by omega)
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, invCount]
    have hperm : (xs ++ g₂ :: g₁ :: suf).Perm (xs ++ g₁ :: g₂ :: suf) :=
      List.Perm.append_left xs (List.Perm.swap g₁ g₂ suf)
    have hlen : ((xs ++ g₂ :: g₁ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length =
                ((xs ++ g₁ :: g₂ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length :=
      (hperm.filter _).length_eq
    omega

theorem swap_in_chain {ops : α → α → Finset α} {goal : α}
    (pre : List (α × α × α)) (g₁ g₂ : α × α × α) (suf : List (α × α × α)) {s : Finset α}
    (h : liveChain ops goal (pre ++ g₁ :: g₂ :: suf) s)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (pre ++ g₂ :: g₁ :: suf) s ∨ build ops goal (pre.length + suf.length + 1) s := by
  induction pre generalizing s with
  | nil =>
    simpa using swap_two h h1 h2
  | cons g pre ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, hout, rest, hs, tail⟩
    rcases ih tail with hswap | hshort
    · exact Or.inl ⟨ha, hb, hab, hz, hout, rest, hs, hswap⟩
    · right
      have hlen : ((a, b, z) :: pre).length + suf.length + 1 = (pre.length + suf.length + 1) + 1 := by
        simp; omega
      rw [hlen]
      refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ hshort⟩
      intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

omit [DecidableEq α] in
theorem find_violation (key : α → ℕ) (last : ℕ) (gs : List (α × α × α))
    (hstart : ∀ g gs', gs = g :: gs' → key g.1 = last ∨ key g.2.1 = last ∨ last ≤ key g.2.2) :
    chainOrd key last gs ∨
    ∃ pre g₁ g₂ suf, gs = pre ++ g₁ :: g₂ :: suf ∧
      key g₂.1 ≠ key g₁.2.2 ∧ key g₂.2.1 ≠ key g₁.2.2 ∧ key g₂.2.2 < key g₁.2.2 := by
  induction gs generalizing last with
  | nil => exact Or.inl trivial
  | cons g₁ rest ih =>
    have hg₁ := hstart g₁ rest rfl
    cases rest with
    | nil => exact Or.inl ⟨hg₁, trivial⟩
    | cons g₂ suf =>
      by_cases hok : key g₂.1 = key g₁.2.2 ∨ key g₂.2.1 = key g₁.2.2 ∨ key g₁.2.2 ≤ key g₂.2.2
      · rcases ih (key g₁.2.2) (fun g gs' heq => by cases heq; exact hok) with hord | ⟨pre, a, b, s', heq, h1, h2, hlt⟩
        · exact Or.inl ⟨hg₁, hord⟩
        · exact Or.inr ⟨g₁ :: pre, a, b, s', by simp [heq], h1, h2, hlt⟩
      · push_neg at hok
        exact Or.inr ⟨[], g₁, g₂, suf, rfl, hok.1, hok.2.1, hok.2.2⟩

theorem normalize_aux {ops : α → α → Finset α} {goal : α} (key : α → ℕ) (av : Finset α) :
    ∀ (m inv : ℕ) (gs : List (α × α × α)) (s : Finset α),
      gs.length ≤ m → invCount key gs ≤ inv → s ⊆ av → liveChain ops goal gs s →
      ∃ gs' : List (α × α × α), gs'.length ≤ m ∧ chainOrd key 0 gs' ∧
        ∃ s' ⊆ av, liveChain ops goal gs' s' := by
  intro m
  induction m with
  | zero =>
    intro inv gs s hlen _ hsub hrun
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], Nat.le_refl 0, trivial, s, hsub, hrun⟩
  | succ m ihm =>
    intro inv
    induction inv with
    | zero =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · exfalso
        have hpos : 0 < invCount key (pre ++ g₁ :: g₂ :: suf) :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (invCount_swap_lt key pre suf g₁ g₂ hlt)
        omega
    | succ inv ihi =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · have hne1 : g₂.1 ≠ g₁.2.2 := fun heq => h1 (congrArg key heq)
        have hne2 : g₂.2.1 ≠ g₁.2.2 := fun heq => h2 (congrArg key heq)
        rcases swap_in_chain pre g₁ g₂ suf hrun hne1 hne2 with hswap | hshort
        · have hlt' := invCount_swap_lt key pre suf g₁ g₂ hlt
          have hlen' : (pre ++ g₂ :: g₁ :: suf).length ≤ m + 1 := by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          exact ihi (pre ++ g₂ :: g₁ :: suf) s hlen' (by omega) hsub hswap
        · have hbm : build ops goal m av := by
            have hle : pre.length + suf.length + 1 ≤ m := by
              simp only [List.length_append, List.length_cons] at hlen; omega
            have hb1 : build ops goal (pre.length + suf.length + 1) av := build_mono hsub hshort
            clear hshort hsub hrun hlen ihm ihi hinv h1 h2 hlt hne1 hne2
            induction hle with
            | refl => exact hb1
            | step _ ih => exact Or.inl ih
          obtain ⟨gs', hlen', s', hsub', hrun'⟩ := compress_chain hbm
          obtain ⟨gs'', hlen'', hord'', s'', hsub'', hrun''⟩ :=
            ihm (invCount key gs') gs' s' hlen' (Nat.le_refl _) hsub' hrun'
          exact ⟨gs'', Nat.le_succ_of_le hlen'', hord'', s'', hsub'', hrun''⟩

theorem normalize_build {ops : α → α → Finset α} {goal : α} (key : α → ℕ)
    {k : ℕ} {av : Finset α} (h : build ops goal k av) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ chainOrd key 0 gs ∧
      ∃ s ⊆ av, liveChain ops goal gs s := by
  obtain ⟨gs, hlen, s, hsub, hrun⟩ := compress_chain h
  exact normalize_aux key av k (invCount key gs) gs s hlen (Nat.le_refl _) hsub hrun

end Live

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y].filter (fun z => z != 0 && z != BitVec.allOnes 128)

def sep (x : W) : BitVec 64 := ((x >>> 64) &&& ~~~x).setWidth 64

def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (64 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (64 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 64, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 128 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {gs : List (W × W × W)} {ws : List W} (h : liveChain basicOps goal gs ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := chain_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 128 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 128, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 128 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x &&& y = 0
      · exact .inl h0
      · by_cases h1 : x &&& y = BitVec.allOnes 128
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x ||| y = 0
      · exact .inl h0
      · by_cases h1 : x ||| y = BitVec.allOnes 128
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 128) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra last : ℕ) (next : ℕ → ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w == a || w == b || r.elem w || (a.toNat != last && b.toNat != last && w.toNat < last) then false
    else
      let v := sep w ||| base
      let wn := w.toNat
      ((v == -1) && next extra wn (w :: r)) ||
      ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) wn (w :: a :: r)) ||
                         ((v ||| sep b == -1) && next (extra - 1) wn (w :: b :: r)))) ||
      ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) wn (w :: a :: b :: r))

def optimized : ℕ → ℕ → ℕ → List W → Bool
  | 0, _, _, ws => ws == [goal]
  | 1, _, _, [a] => a == goal
  | 1, _, _, [a, b] => (a &&& b == goal) || (a ||| b == goal)
  | 1, _, _, _ => false
  | 2, _, _, [a] => a == goal
  | 2, _, _, [a, b] => a == goal || b == goal || (a &&& b == goal) || (a ||| b == goal)
  | 2, _, _, [a, b, c] =>
    (a &&& b &&& c == goal) || (a ||| b ||| c == goal) ||
    ((a &&& b) ||| c == goal) || ((a ||| b) &&& c == goal) ||
    ((a &&& c) ||| b == goal) || ((a ||| c) &&& b == goal) ||
    ((b &&& c) ||| a == goal) || ((b ||| c) &&& a == goal)
  | 2, _, _, _ => false
  | k + 3, extra, last, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra last (optimized (k + 2)) a b r)

theorem dispatch_complete {k extra last : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hna : z ≠ a) (hnb : z ≠ b) (hnr : z ∉ r)
    (hord : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat)
    (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) z.toNat (z :: kept) = true) :
    dispatch extra last next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have hordb : (a.toNat != last && b.toNat != last && decide (z.toNat < last)) = false := by
    rcases hord with h | h | h
    · simp [h]
    · simp [h]
    · have : ¬ (z.toNat < last) := by omega
      simp [this]
  have hcond : (z == a || z == b || r.elem z || (a.toNat != last && b.toNat != last && decide (z.toNat < last))) = false := by
    simp [hna, hnb, hnr, hordb]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem chain_one_pair {a b : W} {gs : List (W × W × W)}
    (h : liveChain basicOps goal gs {a, b}) (hab : a ≠ b) (hlen : gs.length ≤ 1) :
    goal ∈ basicOps a b := by
  cases gs with
  | nil =>
    change ({a, b} : Finset W) = {goal} at h
    have hc := congrArg Finset.card h
    rw [Finset.card_pair hab, Finset.card_singleton] at hc
    omega
  | cons g gs' =>
    cases gs' with
    | cons => simp at hlen
    | nil =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      change insert z rest = {goal} at tail
      have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzg ▸ hz
      · rw [ops_swap]; exact hzg ▸ hz

theorem optimized_one {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 1) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 1 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := by
        have hm : a ∈ ({goal} : Finset W) := h ▸ Finset.mem_singleton_self a
        exact Finset.mem_singleton.mp hm
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    have hzg := chain_one_pair h hab hlen
    simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hzg
    simp only [optimized, Bool.or_eq_true, beq_iff_eq]
    exact hzg.1.imp Eq.symm Eq.symm
  | _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem abs_ops {a b z : W} (hz : z ∈ basicOps a b) (w : W) (hw : w ∈ basicOps z a ∨ w ∈ basicOps z b) :
    w = a ∨ w = b ∨ w = (a &&& b) ∨ w = (a ||| b) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz hw
  rcases hz.1 with rfl | rfl <;> rcases hw with (⟨rfl | rfl, _⟩) | (⟨rfl | rfl, _⟩)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)

theorem optimized_two {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 2) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 2 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a)
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    cases gs with
    | nil =>
      change ({a, b} : Finset W) = {goal} at h
      have hcard := congrArg Finset.card h
      rw [Finset.card_pair hab, Finset.card_singleton] at hcard
      omega
    | cons g gs' =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      have hz_ab : z ∈ basicOps a b := by
        rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rw [ops_swap]; exact hz
      cases gs' with
      | nil =>
        change insert z rest = {goal} at tail
        have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
        have hmem : goal ∈ basicOps a b := hzg ▸ hz_ab
        simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [optimized, Bool.or_eq_true, beq_iff_eq]
        rcases hmem.1 with h1 | h2
        · left; right; exact h1.symm
        · right; exact h2.symm
      | cons g2 gs'' =>
        cases gs'' with
        | cons => simp at hlen
        | nil =>
          have hsub : rest ⊆ {a, b} := by
            intro u hu; rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
          have hcard2 := chain_card tail
          have hzrest : z ∉ rest := fun hm => hout (hsub hm)
          rw [Finset.card_insert_of_notMem hzrest] at hcard2
          simp only [List.length_singleton] at hcard2
          have hrest1 : rest.card = 1 := by
            by_cases he : rest = ∅
            · subst he
              rcases g2 with ⟨u, v, _⟩
              rcases tail with ⟨hu, hv, huv, _⟩
              simp at hu hv
              exact absurd (hu.trans hv.symm) huv
            · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
          rw [hw] at tail hsub
          have hw_ab : w = a ∨ w = b := by
            have := hsub (Finset.mem_singleton_self w); simpa using this
          have hzw : z ≠ w := fun heq => hout (heq ▸ hsub (Finset.mem_singleton_self w))
          have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
          have hres := abs_ops hz_ab goal (hw_ab.elim (fun h => .inl (h ▸ hzg)) (fun h => .inr (h ▸ hzg)))
          simp only [optimized, Bool.or_eq_true, beq_iff_eq]
          rcases hres with h1 | h2 | h3 | h4
          · left; left; left; exact h1.symm
          · left; left; right; exact h2.symm
          · left; right; exact h3.symm
          · right; exact h4.symm
  | [a, b, c], hn, _, h =>
    have hnd1 := List.nodup_cons.mp hn
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun heq => hnd1.1 (by simp [heq])
    have hac : a ≠ c := fun heq => hnd1.1 (by simp [heq])
    have hbc : b ≠ c := fun heq => hnd2.1 (by simp [heq])
    have hlen2 : gs.length = 2 := by
      have hc' := chain_card h
      rw [List.toFinset_card_of_nodup hn] at hc'
      simp at hc'; omega
    match gs, hlen2, h with
    | [(x, y, z), g2], _, h =>
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hcard2 := chain_card tail
      have hzrest : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzrest] at hcard2
      simp only [List.length_singleton] at hcard2
      have hset3 : ([a, b, c] : List W).toFinset = {a, b, c} := by simp
      rw [hset3] at hs hx hy hout
      have hcard3 : ({a, b, c} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hrest1 : rest.card = 1 := by
        have h1 := Finset.card_insert_le x (insert y rest)
        have h2 := Finset.card_insert_le y rest
        rw [← hs, hcard3] at h1
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
      rw [hw] at hs tail
      have hzw : z ≠ w := fun heq => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ Finset.mem_singleton_self w)))
      have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
      have htri : (z ∈ basicOps a b ∧ w = c) ∨ (z ∈ basicOps a c ∧ w = b) ∨ (z ∈ basicOps b c ∧ w = a) := by
        have hwx : w ≠ x := by
          intro heq; subst heq
          have : (insert w (insert y ({w} : Finset W))).card ≤ 2 := by
            rw [Finset.insert_comm, show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le y {w}
          rw [← hs, hcard3] at this; omega
        have hwy : w ≠ y := by
          intro heq; subst heq
          have : (insert x (insert w ({w} : Finset W))).card ≤ 2 := by
            rw [show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le x {w}
          rw [← hs, hcard3] at this; omega
        have hwm : w ∈ ({a, b, c} : Finset W) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hwm
        rcases hwm with rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact absurd rfl hxy
            · exact .inr (.inr ⟨hz, rfl⟩)
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact .inr (.inr ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd rfl hwy
            · exact .inr (.inl ⟨hz, rfl⟩)
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact .inr (.inl ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hwy
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact .inl ⟨hz, rfl⟩
            · exact absurd rfl hwy
          · rcases hy with rfl | rfl | rfl
            · exact .inl ⟨ops_swap _ _ ▸ hz, rfl⟩
            · exact absurd rfl hxy
            · exact absurd rfl hwy
          · exact absurd rfl hwx
      simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at htri hzg
      simp only [optimized, Bool.or_eq_true, beq_iff_eq]
      rcases htri with ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ <;>
        (subst hz1; rcases hzg.1 with hzg | hzg)
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr hzg.symm)))))
      · exact .inl (.inl (.inl (.inl (.inr hzg.symm))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inr hzg.symm)))
      · exact .inl (.inl (.inr hzg.symm))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inr hzg.symm)
      · exact .inr hzg.symm
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
  | _ :: _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem optimized_complete (n : ℕ) (ws : List W) (extra last : ℕ) (gs : List (W × W × W))
    (hn : ws.Nodup) (hlen : gs.length ≤ n)
    (room : extra + ws.length = n + 1)
    (hord : chainOrd BitVec.toNat last gs)
    (h : liveChain basicOps goal gs ws.toFinset) :
    optimized n extra last ws = true := by
  induction n generalizing ws extra last gs with
  | zero =>
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [optimized, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact optimized_one hn hlen h
    | succ m =>
      cases m with
      | zero => exact optimized_two hn hlen h
      | succ p =>
        cases gs with
        | nil => simp [optimized, singleton_list hn h]
        | cons g gs' =>
          rcases g with ⟨a, b, z⟩
          rcases h with ⟨ha, hb, hab, hz, hout, needed, hs, tail⟩
          rcases hord with ⟨hg_ord, hgs_ord⟩
          obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
          have go {a b : W} (perm : ws.Perm (a :: b :: r))
              (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b)
              (hord' : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat) :
              dispatch extra last (optimized (p + 2)) a b r = true := by
            obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
            have hzws : z ∉ a :: b :: r := fun hu => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hu))
            have hna : z ≠ a := fun h => hzws (h ▸ List.mem_cons_self)
            have hnb : z ≠ b := fun h => hzws (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
            have hnr : z ∉ r := fun h => hzws (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            have hznew : z ∉ kept := by
              intro hu
              apply hout
              rw [hset]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
            have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
            have hl : liveChain basicOps goal gs' (z :: kept).toFinset := by
              simpa [hfin] using tail
            have hlen' : gs'.length ≤ p + 2 := by simp at hlen; omega
            have hc := chain_card hl
            rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
            have len := perm.length_eq
            simp only [List.length_cons] at len
            apply dispatch_complete (k := p + 2) (extra := extra) (last := last) (optimized (p + 2))
              hop hna hnb hnr hord' hk (by omega) (by omega) (cuts_full hl)
            apply ih _ _ _ gs' hnd hlen' _ hgs_ord hl
            simp; omega
          simp only [optimized, Bool.or_eq_true, List.any_eq_true]
          right
          rcases hm with direct | swap
          · exact ⟨(a, b, r), direct, go hp hs hz hg_ord⟩
          · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
              (ops_swap a b ▸ hz) (by rcases hg_ord with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))⟩

def A : Fin 4 → Fin 4 → Bool := fun u v : Fin 4 => (4733 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) := [(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 1), (3, 0)]

def negL : List (Fin 4 × Fin 4) := [(0, 1), (1, 3), (2, 0), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]

def samp (k : Fin 128) : Fin 4 × Fin 4 :=
  if k.val < 64 then negL.getD (k.val % 8) (0, 0) else posL.getD ((k.val - 64) / 8) (0, 0)

theorem input_rows : ∀ k : Fin 128,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 128, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 128) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem inputs_nodup : inputs.Nodup := by decide +kernel

def tab0 : List (ℕ × ℕ × List W) :=
  [(0, 0xffffffffffff0303030303030303, [0xffffffffffff0303030303030303, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff000000ffffff1d1d1d1d1d1d1d1d, [0xff000000ffffff1d1d1d1d1d1d1d1d, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (1, 0xff00000000ffffffe1e1e1e1e1e1e1e1, [0xff00000000ffffffe1e1e1e1e1e1e1e1, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff00000000ffffffe1e1e1e1e1e1e1e1, [0xff00000000ffffffe1e1e1e1e1e1e1e1, 0xffffff0101010101010101, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff0000000000000000, [0xff0000000000000000, 0xffffff0101010101010101, 0xff000000ff0000ff0404040404040404, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff000000ffffffff0505050505050505, [0xff000000ffffffff0505050505050505, 0xffffff0101010101010101, 0xff000000ff0000ff0404040404040404, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0x101010101010101, [0x101010101010101, 0xffffff0101010101010101, 0xff00ff000000002121212121212121, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292])]

def tab1 : List (ℕ × ℕ × List W) :=
  [(2, 0xff00ff00ffffff2121212121212121, [0xff00ff00ffffff2121212121212121, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292])]

def tab2 : List (ℕ × ℕ × List W) :=
  [(1, 0xff00ff00ffffff2121212121212121, [0xff00ff00ffffff2121212121212121, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (1, 0xff00ff00ffffff2121212121212121, [0xff00ff00ffffff2121212121212121, 0xff00ff000000002121212121212121, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff00ff00ffffff2121212121212121, [0xff00ff00ffffff2121212121212121, 0xffffff0101010101010101, 0xff00ff000000002121212121212121, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292])]

def tab3 : List (ℕ × ℕ × List W) :=
  [(0, 0xff000000000000000000, [0xff000000000000000000, 0xffffff0101010101010101, 0xff000000ff004848484848484848, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (0, 0xff0000ffffff4949494949494949, [0xff0000ffffff4949494949494949, 0xffffff0101010101010101, 0xff000000ff004848484848484848, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292])]

def tab4 : List (ℕ × ℕ × List W) :=
  [(1, 0xff00000000000000000000, [0xff00000000000000000000, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848])]

def tab5 : List (ℕ × ℕ × List W) :=
  [(0, 0xff00000000000000000000, [0xff00000000000000000000, 0xffffff0101010101010101, 0xff00009292929292929292, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (0, 0xffffff9393939393939393, [0xffffff9393939393939393, 0xffffff0101010101010101, 0xff00009292929292929292, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (1, 0xffffffff0000001e1e1e1e1e1e1e1e, [0xffffffff0000001e1e1e1e1e1e1e1e, 0xffffff0000000202020202020202, 0xffffff0101010101010101, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xffffffff0000001e1e1e1e1e1e1e1e, [0xffffffff0000001e1e1e1e1e1e1e1e, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xffffff0101010101010101, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (1, 0xff00ffffff000000e2e2e2e2e2e2e2e2, [0xff00ffffff000000e2e2e2e2e2e2e2e2, 0xffffff0000000202020202020202, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff00ffffff000000e2e2e2e2e2e2e2e2, [0xff00ffffff000000e2e2e2e2e2e2e2e2, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff0000000000000000000000, [0xff0000000000000000000000, 0xffffff0000000202020202020202, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff00ffffff0000ff0606060606060606, [0xff00ffffff0000ff0606060606060606, 0xffffff0000000202020202020202, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff000000000000000000000000, [0xff000000000000000000000000, 0xffffff0000000202020202020202, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xffffffff0000002323232323232323, [0xffffffff0000002323232323232323, 0xffffff0000000202020202020202, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292])]

def tab6 : List (ℕ × ℕ × List W) :=
  [(0, 0xff00000000000000000000000000, [0xff00000000000000000000000000, 0xffffff0000000202020202020202, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (0, 0xffffff00ff004a4a4a4a4a4a4a4a, [0xffffff00ff004a4a4a4a4a4a4a4a, 0xffffff0000000202020202020202, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (0, 0x202020202020202, [0x202020202020202, 0xffffff0000000202020202020202, 0xff00009292929292929292, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848])]

def tab7 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffffff00009292929292929292, [0xffffffff00009292929292929292, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848])]

def tab8 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffffff00009292929292929292, [0xffffffff00009292929292929292, 0xffffff0000000202020202020202, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848])]

def tab9 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffffff00009292929292929292, [0xffffffff00009292929292929292, 0xff00009292929292929292, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (0, 0xffffffff00009292929292929292, [0xffffffff00009292929292929292, 0xffffff0000000202020202020202, 0xff00009292929292929292, 0xffffff0101010101010101, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (0, 0xffff000000000000fcfcfcfcfcfcfcfc, [0xffff000000000000fcfcfcfcfcfcfcfc, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0x404040404040404, [0x404040404040404, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (2, 0xffff0000ff0000ff1c1c1c1c1c1c1c1c, [0xffff0000ff0000ff1c1c1c1c1c1c1c1c, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (1, 0xffff0000ff0000ff1c1c1c1c1c1c1c1c, [0xffff0000ff0000ff1c1c1c1c1c1c1c1c, 0xff0000000000001c1c1c1c1c1c1c1c, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (1, 0xffff0000ff0000ff1c1c1c1c1c1c1c1c, [0xffff0000ff0000ff1c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xffff0000ff0000ff1c1c1c1c1c1c1c1c, [0xffff0000ff0000ff1c1c1c1c1c1c1c1c, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292])]

def tab10 : List (ℕ × ℕ × List W) :=
  [(1, 0xff0000000000000000000000000000, [0xff0000000000000000000000000000, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff0000000000000000000000000000, [0xff0000000000000000000000000000, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff00ff000000003d3d3d3d3d3d3d3d, [0xff00ff000000003d3d3d3d3d3d3d3d, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0x808080808080808, [0x808080808080808, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292])]

def tab11 : List (ℕ × ℕ × List W) :=
  [(2, 0xffff000000ff005c5c5c5c5c5c5c5c, [0xffff000000ff005c5c5c5c5c5c5c5c, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (1, 0xffff000000ff005c5c5c5c5c5c5c5c, [0xffff000000ff005c5c5c5c5c5c5c5c, 0xff0000000000001c1c1c1c1c1c1c1c, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (1, 0xffff000000ff005c5c5c5c5c5c5c5c, [0xffff000000ff005c5c5c5c5c5c5c5c, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (0, 0xffff000000ff005c5c5c5c5c5c5c5c, [0xffff000000ff005c5c5c5c5c5c5c5c, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (0, 0x1010101010101010, [0x1010101010101010, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848])]

def tab12 : List (ℕ × ℕ × List W) :=
  [(2, 0xff000000ff00009e9e9e9e9e9e9e9e, [0xff000000ff00009e9e9e9e9e9e9e9e, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848])]

def tab13 : List (ℕ × ℕ × List W) :=
  [(1, 0xff000000ff00009e9e9e9e9e9e9e9e, [0xff000000ff00009e9e9e9e9e9e9e9e, 0xff0000000000001c1c1c1c1c1c1c1c, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (1, 0xff000000ff00009e9e9e9e9e9e9e9e, [0xff000000ff00009e9e9e9e9e9e9e9e, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (0, 0xff000000ff00009e9e9e9e9e9e9e9e, [0xff000000ff00009e9e9e9e9e9e9e9e, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848])]

def tab14 : List (ℕ × ℕ × List W) :=
  [(1, 0xff000000000000000000000000000000, [0xff000000000000000000000000000000, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff000000000000000000000000000000, [0xff000000000000000000000000000000, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xff000000ff0000ffe4e4e4e4e4e4e4e4, [0xff000000ff0000ffe4e4e4e4e4e4e4e4, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0x2020202020202020, [0x2020202020202020, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292])]

def tab15 : List (ℕ × ℕ × List W) :=
  [(2, 0xffff00ff00000000e1e1e1e1e1e1e1e1, [0xffff00ff00000000e1e1e1e1e1e1e1e1, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (1, 0xffff00ff00000000e1e1e1e1e1e1e1e1, [0xffff00ff00000000e1e1e1e1e1e1e1e1, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (1, 0xffff00ff00000000e1e1e1e1e1e1e1e1, [0xffff00ff00000000e1e1e1e1e1e1e1e1, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0xffff00ff00000000e1e1e1e1e1e1e1e1, [0xffff00ff00000000e1e1e1e1e1e1e1e1, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xff00009292929292929292]), (0, 0x4040404040404040, [0x4040404040404040, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (2, 0xff00ff000000ff00e8e8e8e8e8e8e8e8, [0xff00ff000000ff00e8e8e8e8e8e8e8e8, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (1, 0xff00ff000000ff00e8e8e8e8e8e8e8e8, [0xff00ff000000ff00e8e8e8e8e8e8e8e8, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (1, 0xff00ff000000ff00e8e8e8e8e8e8e8e8, [0xff00ff000000ff00e8e8e8e8e8e8e8e8, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (0, 0xff00ff000000ff00e8e8e8e8e8e8e8e8, [0xff00ff000000ff00e8e8e8e8e8e8e8e8, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (0, 0x8080808080808080, [0x8080808080808080, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (2, 0xff00000000ff0000f2f2f2f2f2f2f2f2, [0xff00000000ff0000f2f2f2f2f2f2f2f2, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (1, 0xff00000000ff0000f2f2f2f2f2f2f2f2, [0xff00000000ff0000f2f2f2f2f2f2f2f2, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (1, 0xff00000000ff0000f2f2f2f2f2f2f2f2, [0xff00000000ff0000f2f2f2f2f2f2f2f2, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (0, 0xff00000000ff0000f2f2f2f2f2f2f2f2, [0xff00000000ff0000f2f2f2f2f2f2f2f2, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (0, 0xffff00ffff0000ff2525252525252525, [0xffff00ffff0000ff2525252525252525, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff004848484848484848, 0xff00009292929292929292])]

def tab16 : List (ℕ × ℕ × List W) :=
  [(1, 0xff00ff00ff00ffff4c4c4c4c4c4c4c4c, [0xff00ff00ff00ffff4c4c4c4c4c4c4c4c, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (0, 0xff00ff00ff00ffff4c4c4c4c4c4c4c4c, [0xff00ff00ff00ffff4c4c4c4c4c4c4c4c, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff00009292929292929292]), (1, 0xff000000ffff00ff9696969696969696, [0xff000000ffff00ff9696969696969696, 0xff000000ff0000ff0404040404040404, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (0, 0xff000000ffff00ff9696969696969696, [0xff000000ffff00ff9696969696969696, 0xff000000ff0000ff0404040404040404, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848]), (0, 0xffffff0000ff006969696969696969, [0xffffff0000ff006969696969696969, 0xff00ff000000002121212121212121, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00009292929292929292]), (0, 0xff00ff00ff0000b3b3b3b3b3b3b3b3, [0xff00ff00ff0000b3b3b3b3b3b3b3b3, 0xff00ff000000002121212121212121, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff000000ff004848484848484848])]

def tab17 : List (ℕ × ℕ × List W) :=
  [(1, 0xff0000ffff00dadadadadadadada, [0xff0000ffff00dadadadadadadada, 0xff000000ff004848484848484848, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121]), (0, 0xff0000ffff00dadadadadadadada, [0xff0000ffff00dadadadadadadada, 0xff000000ff004848484848484848, 0xff00009292929292929292, 0xffffff0101010101010101, 0xffffff0000000202020202020202, 0xff0000000000001c1c1c1c1c1c1c1c, 0xff00000000000000e0e0e0e0e0e0e0e0, 0xff000000ff0000ff0404040404040404, 0xff00ff000000002121212121212121])]

def table : List (ℕ × ℕ × List W) := tab0 ++ tab1 ++ tab2 ++ tab3 ++ tab4 ++ tab5 ++ tab6 ++ tab7 ++ tab8 ++ tab9 ++ tab10 ++ tab11 ++ tab12 ++ tab13 ++ tab14 ++ tab15 ++ tab16 ++ tab17

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf0 : tab0.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf1 : tab1.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf2 : tab2.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf3 : tab3.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf4 : tab4.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf5 : tab5.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf6 : tab6.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf7 : tab7.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf8 : tab8.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf9 : tab9.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf10 : tab10.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf11 : tab11.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf12 : tab12.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf13 : tab13.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf14 : tab14.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf15 : tab15.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf16 : tab16.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem leaf17 : tab17.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

theorem leaf_all : table.all (fun c => !(optimized 8 c.1 c.2.1 c.2.2)) = true := by
  simp only [table, List.all_append, leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, leaf8, leaf9, leaf10, leaf11, leaf12, leaf13, leaf14, leaf15, leaf16, leaf17, Bool.and_self]

def optT (e last : ℕ) (ws : List W) : Bool := if (e, last, ws) ∈ table then false else optimized 8 e last ws

theorem optT_eq : optT = optimized 8 := by
  funext e last ws
  unfold optT
  split_ifs with h
  · have hc := List.all_eq_true.mp leaf_all _ h
    dsimp only at hc
    revert hc
    cases optimized 8 e last ws <;> simp
  · rfl

def optRoot (e last : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatch e last optT a b r)

theorem optRoot_eq : optRoot = optimized 9 := by
  funext e last ws
  simp only [optRoot, optT_eq, optimized]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem all_front : inputs.sublists.all
    (fun l => decide (10 < l.length) || (cuts l != -1) || !(optRoot (10 - l.length) 0 l)) = true := by
  decide +kernel

theorem noBuild143 (run : build basicOps goal 9 inputs.toFinset) : False := by
  obtain ⟨gs, hlen, hord, S, hsub, hl⟩ := normalize_build BitVec.toNat run
  have hlenk : gs.length ≤ 9 := hlen
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := chain_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcuts : cuts l = -1 := cuts_full (hlS ▸ hl)
  have hsearch := optimized_complete 9 l (10 - l.length) 0 gs hnd hlenk (by omega) hord (hlS ▸ hl)
  rw [← optRoot_eq] at hsearch
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (10 < l.length) = false := by simp; omega
  have h5 : (cuts l != -1) = false := by simp [hcuts]
  rw [h4, h5, hsearch] at hrow
  exact Bool.noConfusion hrow

end Prior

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

namespace Mono124143

open BuildSymmetry CircuitSupport FrontierChecker

abbrev Wire := BitVec 36

def goal : Wire := 2617310191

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

def required143 : List Wire := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 67645734912]
def optional143 : Finset Wire := {16515072}
def seeds143 : List (List Wire) := [[63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 67645734912], [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040, 67645734912]]
def reqIndex (j : Fin 11) : Fin 12 := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11].getD j.val 0
def posCell (j : Fin 11) : Nat := [0, 6, 12, 26, 31, 0, 1, 2, 3, 28, 5].getD j.val 0
def negCell (j : Fin 11) : Nat := [18, 18, 18, 20, 19, 4, 4, 4, 4, 24, 4].getD j.val 0

theorem initial_seeds {n : Nat} {s : Finset Wire} (h : Used ops goal n s) (hn : n ≤ 12)
    (inside : s ⊆ PhysicalMono124210.initial) : ∃ xs ∈ seeds143, xs.toFinset = s := by
  have pairs : ∀ j : Fin 11, goal.getLsbD (posCell j) = true ∧ goal.getLsbD (negCell j) = false ∧
      ∀ i : Fin 12, PhysicalMono124210.input i ≠ PhysicalMono124210.input (reqIndex j) →
        (PhysicalMono124210.input i).getLsbD (posCell j) ≤ (PhysicalMono124210.input i).getLsbD (negCell j) := by decide +kernel
  have force : ∀ j : Fin 11, PhysicalMono124210.input (reqIndex j) ∈ s := by
    intro j
    by_contra absent
    have order := build_order h.to_build (p := posCell j) (q := negCell j) (fun v mem => by
      obtain eq | rv := Finset.mem_insert.mp (inside mem)
      · exact False.elim (no_zero_used h (eq ▸ mem))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rv
        exact (pairs j).2.2 i (fun e => absent (e ▸ mem)))
    rw [(pairs j).1,(pairs j).2.1] at order
    exact (by decide : ¬ true ≤ false) order
  have required : required143.toFinset ⊆ s := by
    rw [show required143.toFinset = Finset.univ.image (fun j : Fin 11 => PhysicalMono124210.input (reqIndex j)) from by decide +kernel]
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact force j
  have subset : s \ required143.toFinset ⊆ optional143 := by
    intro v hv
    obtain ⟨mem,notReq⟩ := Finset.mem_sdiff.mp hv
    have union : PhysicalMono124210.initial = insert 0 (required143.toFinset ∪ optional143) := by decide +kernel
    have pos := inside mem
    rw [union,Finset.mem_insert,Finset.mem_union] at pos
    rcases pos with rfl | hr | hopt
    · exact False.elim (no_zero_used h mem)
    · exact False.elim (notReq hr)
    · exact hopt
  have few : (s \ required143.toFinset).card ≤ 1 :=
    (Finset.card_le_card subset).trans (show optional143.card ≤ 1 by decide)
  have finite : ∀ t ∈ optional143.powerset, t.card ≤ 1 → required143.toFinset ∪ t ∈ seeds143.map List.toFinset := by decide +kernel
  have seed := finite _ (Finset.mem_powerset.mpr subset) few
  obtain ⟨xs,mem,eq⟩ := List.mem_map.mp seed
  exact ⟨xs,mem,eq.trans (Finset.union_sdiff_of_subset required)⟩

theorem physical_seeds (C : Circuit) (basis : Monotone2 C)
    (fits : Represents (fun i j : Fin 6 => (2617310191 : Nat).testBit (6*i.val+j.val)) C)
    (bound : C.size ≤ 12) : ∃ k ≤ 12, ∃ xs ∈ seeds143, Used ops goal k xs.toFinset := by
  have built : BuildSymmetry.build ops goal C.size PhysicalMono124210.initial := by
    apply PhysicalMono124210.build_of_representation goal (by decide) C basis
    intro i j
    rw [fits]
    have bounded : 6*i.val+j.val < 36 := by omega
    simp only [PhysicalMono124210.table, goal, show (2617310191 : Wire) = BitVec.ofNat 36 2617310191 from rfl,
      BitVec.getLsbD_ofNat, bounded, decide_true, Bool.true_and]
  obtain ⟨n, hn, s, sub, h⟩ := CircuitSupport.extract_used _ _ _ _ built
  obtain ⟨xs,hm,eq⟩ := initial_seeds h (hn.trans bound) sub
  exact ⟨n,hn.trans bound,xs,hm,eq ▸ h⟩

end Mono124143
end FrontierBase

namespace FrontierBase.Lift143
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

private def chart (i : Fin 128) : Fin 36 :=
  let v := PEqualNP.Outside.V_meta_124143__k13.Prior.samp i
  Fin.ofNat 36 (([7, 25, 13, 31, 9, 27, 15, 33, 10, 28, 16, 34, 11, 29, 17, 35] : List Nat).getD (4 * v.1.val + v.2.val) 0)

private def pack (v : BitVec 36) := PackedPairCover.packBy chart v
private theorem pack_and (a b : BitVec 36) : pack (a &&& b) = pack a &&& pack b := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  let j : Fin 128 := ⟨n,hn⟩
  change (pack (a &&& b)).getLsbD j.val = (pack a &&& pack b).getLsbD j.val
  simp only [pack,PackedPairCover.packBy_get,BitVec.getLsbD_and]
private theorem pack_or (a b : BitVec 36) : pack (a ||| b) = pack a ||| pack b := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  let j : Fin 128 := ⟨n,hn⟩
  change (pack (a ||| b)).getLsbD j.val = (pack a ||| pack b).getLsbD j.val
  simp only [pack,PackedPairCover.packBy_get,BitVec.getLsbD_or]

open PEqualNP.Outside.V_meta_124143__k13

private theorem old_build {n : Nat} {s : Finset (BitVec 128)} {g : BitVec 128}
    (b : build PhysicalMono124210.ops g n s) : Prior.build Prior.basicOps g n s := by
  induction n generalizing s with
  | zero => exact b
  | succ n ih =>
    rcases b with skip | ⟨a, ha, b, hb, ab, z, hz, result⟩
    · exact Or.inl (ih skip)
    · apply Or.inr
      refine ⟨a,ha,b,hb,ab,z,?_,ih result⟩
      simpa only [PhysicalMono124210.ops, Prior.basicOps, Prior.ops, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_filter,
        List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne] using hz

theorem lowerFromSmall
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (he : PEqualNP.Represents.Represents (fun i j : Fin 6 => (2617310191 : Nat).testBit (6*i.val+j.val)) C) : 13 ≤ C.size := by
  by_contra! hsize
  obtain ⟨k,hk,xs,mem,used⟩ := Mono124143.physical_seeds C hm he (by omega)
  have exactGoal : pack Mono124143.goal = Prior.goal := by decide +kernel
  have good : Good (pack Mono124143.goal) := by rw [exactGoal]; decide
  have terms : ∀ xs ∈ Mono124143.seeds143, 3 ≤ (lost pack xs.toFinset).card ∧ kept pack xs.toFinset ⊆ Prior.inputs.toFinset := by decide +kernel
  have ⟨m,hm0,builds⟩ := project_used pack pack_and pack_or good used
  rw [exactGoal] at builds
  obtain ⟨loss,inc⟩ := terms xs mem
  apply Prior.noBuild143
  apply old_build
  exact NormalizeCircuits.build_more_fuel _ _ _ (by omega) (build_more_inputs _ _ _ inc builds)
end FrontierBase.Lift143

namespace ValueUpper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def gates : List Gate := [
  ⟨.or,[1,0]⟩,
  ⟨.or,[2,12]⟩,
  ⟨.or,[5,13]⟩,
  ⟨.or,[9,8]⟩,
  ⟨.or,[15,6]⟩,
  ⟨.or,[10,15]⟩,
  ⟨.and,[4,17]⟩,
  ⟨.and,[14,7]⟩,
  ⟨.or,[18,19]⟩,
  ⟨.and,[12,11]⟩,
  ⟨.or,[20,21]⟩,
  ⟨.and,[13,16]⟩,
  ⟨.or,[22,23]⟩]

def witness : Circuit := ⟨gates,24⟩

theorem upper : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) =>
      Nat.testBit 2617310191 (6 * i.val + j.val)) C := by
  refine ⟨witness,?_,?_,by decide,?_⟩
  · simp [Monotone2,witness,gates]
  · intro j hj
    change j < 13 at hj
    interval_cases j <;> simp [gateAt,witness,gates,List.getD]
  · decide +kernel

end ValueUpper

end PEqualNP.Outside.V_meta_124143__k13

theorem PEqualNP.Outside.V_meta_124143__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2617310191 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2617310191 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124143__k13.ValueUpper.upper, ?_⟩
  intro C hm _ he
  exact PEqualNP.Outside.V_meta_124143__k13.FrontierBase.Lift143.lowerFromSmall C hm he
