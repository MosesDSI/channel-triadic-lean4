import ChannelTriadic.Core

/-!
  ChannelTriadic.ChannelGraph —
  Finite discrete communication channel capacity & cut-resistance at true `0` axioms:

    1. Pure `Nat` / `List` path membership (`InList`, `InPathList`), decidable `natEqBool`
       and `inListBool` (zero wildcards -> zero `_sparseCasesOn`, zero `propext`, zero `decide`).
    2. Disjoint relay paths (`DisjointRelays`, `PairwiseDisjoint`) and cut survival (`PathSurvives`).
    3. Key pigeonhole lemma (`cut_hit_at_most_one`): removing any single relay node `v` hits
       at most ONE path in a pairwise-disjoint family.
    4. Multi-cut induction (`cut_surviving_paths`) and headline theorem
       (`cut_resistance_of_disjoint_paths`): any channel carrying `k` internally vertex-disjoint
       paths strictly survives EVERY removal of `< k` relay nodes, leaving at least one intact path.
    5. Concrete resilience ladder (`k = 1` fragile, `k = 2` survives any 1-cut, `k = 3`, `k = 4`,
       `k = 21` survives any `< 21` cuts) plus load-bearing negative control
       (`shared_bottleneck_breaks_resilience`: dropping internal disjointness lets a 1-node cut
       collapse a 2-path channel).

  Zero Mathlib, zero axioms, zero transitive NatOps, zero Quot, zero decide, zero macros.
-/

set_option genInjectivity false

namespace ChannelTriadic

/-! ## Section 1: Pure Structural List Membership & Computable Decidability -/

def natEqBool : Nat → Nat → Bool
  | 0,     0     => true
  | 0,     _ + 1 => false
  | _ + 1, 0     => false
  | a + 1, b + 1 => natEqBool a b

theorem natEqBool_refl : ∀ a : Nat, natEqBool a a = true
  | 0     => rfl
  | a + 1 => natEqBool_refl a

theorem natEqBool_true_iff : ∀ a b : Nat, natEqBool a b = true ↔ a = b
  | 0,     0     => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0,     _ + 1 => ⟨fun h => Bool.noConfusion h, fun h => False.elim (nat_zero_ne_succ _ h)⟩
  | _ + 1, 0     => ⟨fun h => Bool.noConfusion h, fun h => False.elim (nat_succ_ne_zero _ h)⟩
  | a + 1, b + 1 =>
    let ih := natEqBool_true_iff a b
    ⟨fun h => congrArg Nat.succ (ih.mp h), fun h => ih.mpr (nat_succ_inj h)⟩

theorem natEqBool_false_iff (a b : Nat) : natEqBool a b = false ↔ a ≠ b := by
  cases h : natEqBool a b with
  | true =>
    have heq : a = b := (natEqBool_true_iff a b).mp h
    exact ⟨fun hf => Bool.noConfusion hf, fun hne => False.elim (hne heq)⟩
  | false =>
    exact ⟨fun _ heq => Bool.noConfusion (Eq.trans (Eq.symm h) ((natEqBool_true_iff a b).mpr heq)),
           fun _ => rfl⟩

/-- Pure inductive membership in a list of relay node IDs. -/
inductive InList (v : Nat) : List Nat → Prop where
  | head (xs : List Nat) : InList v (v :: xs)
  | tail {x : Nat} {xs : List Nat} : InList v xs → InList v (x :: xs)

def inListBool (v : Nat) : List Nat → Bool
  | []      => false
  | x :: xs =>
    match natEqBool v x with
    | true  => true
    | false => inListBool v xs

theorem inListBool_true_iff (v : Nat) : ∀ xs : List Nat, inListBool v xs = true ↔ InList v xs
  | []      => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | x :: xs => by
    change (match natEqBool v x with | true => true | false => inListBool v xs) = true ↔ InList v (x :: xs)
    cases h : natEqBool v x with
    | true =>
      have heq : v = x := (natEqBool_true_iff v x).mp h
      exact ⟨fun _ => Eq.subst (motive := fun t => InList v (t :: xs)) heq (InList.head xs),
             fun _ => rfl⟩
    | false =>
      have hne : v ≠ x := (natEqBool_false_iff v x).mp h
      have ih := inListBool_true_iff v xs
      constructor
      · intro ht; exact InList.tail (ih.mp ht)
      · intro hin
        cases hin with
        | head => exact False.elim (hne rfl)
        | tail htail => exact ih.mpr htail

theorem inListBool_false_iff (v : Nat) (xs : List Nat) :
    inListBool v xs = false ↔ ¬ InList v xs := by
  cases h : inListBool v xs with
  | true =>
    exact ⟨fun hf => Bool.noConfusion hf, fun hn => False.elim (hn ((inListBool_true_iff v xs).mp h))⟩
  | false =>
    exact ⟨fun _ hin => Bool.noConfusion (Eq.trans (Eq.symm h) ((inListBool_true_iff v xs).mpr hin)),
           fun _ => rfl⟩

/-- Pure inductive membership in a family of paths. -/
inductive InPathList (p : List Nat) : List (List Nat) → Prop where
  | head (ps : List (List Nat)) : InPathList p (p :: ps)
  | tail {q : List Nat} {ps : List (List Nat)} : InPathList p ps → InPathList p (q :: ps)

/-! ## Section 2: Internally Vertex-Disjoint Paths & Cut Survival -/

def DisjointRelays (p q : List Nat) : Prop :=
  ∀ v : Nat, InList v p → InList v q → False

inductive PairwiseDisjoint : List (List Nat) → Prop where
  | nil : PairwiseDisjoint []
  | cons {p : List Nat} {ps : List (List Nat)} :
      (∀ q : List Nat, InPathList q ps → DisjointRelays p q) →
      PairwiseDisjoint ps →
      PairwiseDisjoint (p :: ps)

def PathSurvives (cut path : List Nat) : Prop :=
  ∀ v : Nat, InList v path → InList v cut → False

/-- Key pigeonhole lemma: in any pairwise-disjoint family of paths `ps`, cutting a single
    relay node `v` eliminates at most ONE path (`ps.length <= ps'.length + 1`). -/
theorem cut_hit_at_most_one (v : Nat) :
    ∀ {ps : List (List Nat)}, PairwiseDisjoint ps →
    ∃ ps' : List (List Nat),
      PairwiseDisjoint ps' ∧
      (∀ p : List Nat, InPathList p ps' → InPathList p ps ∧ ¬ InList v p) ∧
      NatLe ps.length (ps'.length + 1)
  | [], PairwiseDisjoint.nil =>
    ⟨[], PairwiseDisjoint.nil, (fun _ h => nomatch h), ⟨1, rfl⟩⟩
  | p :: rest, PairwiseDisjoint.cons hdisj hrest => by
    cases hb : inListBool v p with
    | true =>
      -- `v` hits `p`, so by pairwise disjointness NO path in `rest` can contain `v`!
      have hv_in_p : InList v p := (inListBool_true_iff v p).mp hb
      refine ⟨rest, hrest, ?_, natLe_refl (rest.length + 1)⟩
      intro q hq
      exact ⟨InPathList.tail hq, fun hv_in_q => hdisj q hq v hv_in_p hv_in_q⟩
    | false =>
      -- `v` misses `p`; recurse on `rest` and keep `p`!
      have hv_not_p : ¬ InList v p := (inListBool_false_iff v p).mp hb
      let ⟨rest', hpd', hsub', hlen'⟩ := cut_hit_at_most_one v hrest
      have hdisj' : ∀ q : List Nat, InPathList q rest' → DisjointRelays p q :=
        fun q hq => hdisj q (hsub' q hq).1
      refine ⟨p :: rest', PairwiseDisjoint.cons hdisj' hpd', ?_, ?_⟩
      · intro q hq
        cases hq with
        | head => exact ⟨InPathList.head rest, hv_not_p⟩
        | tail hqt =>
          let ⟨hq_in, hq_no_v⟩ := hsub' q hqt
          exact ⟨InPathList.tail hq_in, hq_no_v⟩
      · -- (rest.length + 1) <= (rest'.length + 1) + 1
        match hlen' with
        | ⟨k, hk⟩ =>
          refine ⟨k, ?_⟩
          change (rest.length + 1) + k = (rest'.length + 1) + 1
          rw [nat_succ_add rest.length k, hk]

/-- Multi-cut induction: cutting `cut.length` relay nodes from a pairwise-disjoint family `ps`
    leaves a surviving subfamily `ps'` with `ps.length <= ps'.length + cut.length`. -/
theorem cut_surviving_paths :
    ∀ (cut : List Nat) {ps : List (List Nat)}, PairwiseDisjoint ps →
    ∃ ps' : List (List Nat),
      PairwiseDisjoint ps' ∧
      (∀ p : List Nat, InPathList p ps' → InPathList p ps ∧ PathSurvives cut p) ∧
      NatLe ps.length (ps'.length + cut.length)
  | [], ps, hpd =>
    ⟨ps, hpd, (fun _ hp => ⟨hp, (fun _ _ hcut => nomatch hcut)⟩), natLe_refl ps.length⟩
  | v :: vs, ps, hpd => by
    let ⟨ps1, hpd1, hsub1, hlen1⟩ := cut_hit_at_most_one v hpd
    let ⟨ps2, hpd2, hsub2, hlen2⟩ := cut_surviving_paths vs hpd1
    refine ⟨ps2, hpd2, ?_, ?_⟩
    · intro p hp2
      let ⟨hp1, hsurv_vs⟩ := hsub2 p hp2
      let ⟨hp, hno_v⟩ := hsub1 p hp1
      refine ⟨hp, ?_⟩
      intro u hu hcut
      cases hcut with
      | head => exact hno_v hu
      | tail hvs => exact hsurv_vs u hu hvs
    · -- ps.length <= ps1.length + 1 <= (ps2.length + vs.length) + 1 = ps2.length + (vs.length + 1)
      have h1 : NatLe (ps1.length + 1) ((ps2.length + vs.length) + 1) :=
        nat_add_le_add hlen2 (natLe_refl 1)
      have h2 : (ps2.length + vs.length) + 1 = ps2.length + (vs.length + 1) :=
        nat_add_assoc ps2.length vs.length 1
      exact natLe_trans hlen1 (Eq.subst (motive := fun t => NatLe (ps1.length + 1) t) h2 h1)

/-- **Headline Cut-Resistance Theorem**: Any channel carrying `k = ps.length` internally
    vertex-disjoint paths strictly survives EVERY cut of `< k` relay nodes, leaving at least
    one completely intact path. -/
theorem cut_resistance_of_disjoint_paths {ps : List (List Nat)} (hpd : PairwiseDisjoint ps)
    (cut : List Nat) (hlt : NatLt cut.length ps.length) :
    ∃ p : List Nat, InPathList p ps ∧ PathSurvives cut p := by
  let ⟨ps', _, hsub, hlen⟩ := cut_surviving_paths cut hpd
  cases ps' with
  | nil =>
    have hle : NatLe ps.length cut.length :=
      Eq.subst (motive := fun t => NatLe ps.length t) (nat_zero_add cut.length) hlen
    exact False.elim (nat_not_le_of_lt hlt hle)
  | cons p0 _ =>
    exact ⟨p0, hsub p0 (InPathList.head _)⟩

/-! ## Section 3: Concrete Resilience Ladder (`k = 1, 2, 3, 4, 21`) & Negative Control -/

/-- `k = 1` (single unopposed path) is fragile: a 1-node cut collapses it completely. -/
theorem single_path_fragile (v : Nat) :
    ¬ PathSurvives [v] [v] :=
  fun h => h v (InList.head []) (InList.head [])

/-- `k = 2` (minimal duplex opposition): survives EVERY 1-node cut. -/
theorem two_paths_survive_any_single_cut {p1 p2 : List Nat} (hdisj : DisjointRelays p1 p2)
    (v : Nat) : ∃ p : List Nat, InPathList p [p1, p2] ∧ PathSurvives [v] p := by
  have hpd : PairwiseDisjoint [p1, p2] :=
    PairwiseDisjoint.cons
      (fun q hq => by
        cases hq with
        | head => exact hdisj
        | tail ht => cases ht)
      (PairwiseDisjoint.cons (fun _ h => nomatch h) PairwiseDisjoint.nil)
  exact cut_resistance_of_disjoint_paths hpd [v] ⟨0, rfl⟩

/-- Constructive `k`-disjoint-path builder (`[start], [start+1], ..., [start+k-1]`),
    witnessing non-vacuity for ANY integer capacity `k : Nat` (including `k = 2, 3, 4, 6, 21`). -/
def singletonPaths (start : Nat) : Nat → List (List Nat)
  | 0     => []
  | k + 1 => [start] :: singletonPaths (start + 1) k

theorem singletonPaths_length (start : Nat) : ∀ k : Nat, (singletonPaths start k).length = k
  | 0     => rfl
  | k + 1 => congrArg Nat.succ (singletonPaths_length (start + 1) k)

private theorem in_singletonPaths_ge (start : Nat) :
    ∀ (k : Nat) (q : List Nat), InPathList q (singletonPaths start k) →
      ∀ v : Nat, InList v q → NatLe start v
  | 0,     _, h, _, _ => nomatch h
  | k + 1, q, h, v, hv => by
    cases h with
    | head =>
      cases hv with
      | head => exact natLe_refl start
      | tail ht => cases ht
    | tail hrest =>
      exact natLe_trans ⟨1, rfl⟩ (in_singletonPaths_ge (start + 1) k q hrest v hv)

theorem singletonPaths_disjoint (start : Nat) :
    ∀ k : Nat, PairwiseDisjoint (singletonPaths start k)
  | 0     => PairwiseDisjoint.nil
  | k + 1 =>
    PairwiseDisjoint.cons
      (fun q hq v hv1 hv2 => by
        cases hv1 with
        | head =>
          have hge : NatLe (start + 1) start := in_singletonPaths_ge (start + 1) k q hq start hv2
          exact nat_not_le_of_lt (nat_lt_succ_self start) hge
        | tail ht => cases ht)
      (singletonPaths_disjoint (start + 1) k)

/-- Concrete `k`-path resilience witness for EVERY `k : Nat` (including `k = 2, 3, 4, 6, 21`):
    there exists a `k`-path channel surviving EVERY removal of `< k` relay nodes. -/
theorem exists_k_cut_resistant_channel (k : Nat) :
    ∃ ps : List (List Nat),
      ps.length = k ∧
      PairwiseDisjoint ps ∧
      ∀ cut : List Nat, NatLt cut.length k →
        ∃ p : List Nat, InPathList p ps ∧ PathSurvives cut p :=
  ⟨singletonPaths 1 k, singletonPaths_length 1 k, singletonPaths_disjoint 1 k,
   fun cut hlt =>
     cut_resistance_of_disjoint_paths (singletonPaths_disjoint 1 k) cut
       (Eq.subst (motive := fun t => NatLt cut.length t) (singletonPaths_length 1 k).symm hlt)⟩

/-- **Load-bearing negative control**: dropping internal disjointness (2 distinct paths
    `[10, 99]` and `[20, 99]` sharing a single bottleneck relay `99`) allows a single
    1-node cut `[99]` to collapse BOTH paths simultaneously. -/
theorem shared_bottleneck_breaks_resilience :
    ∃ p1 p2 : List Nat,
      p1 ≠ p2 ∧
      ¬ PathSurvives [99] p1 ∧
      ¬ PathSurvives [99] p2 :=
  ⟨[10, 99], [20, 99],
   fun heq => by
     have h10 : 10 = 20 := List.cons.inj heq |>.1
     have hlt : NatLt 10 20 := ⟨9, rfl⟩
     exact natLt_irrefl 10 (Eq.subst (motive := fun t => NatLt 10 t) h10.symm hlt),
   fun h => h 99 (InList.tail (InList.head [])) (InList.head []),
   fun h => h 99 (InList.tail (InList.head [])) (InList.head [])⟩

end ChannelTriadic
