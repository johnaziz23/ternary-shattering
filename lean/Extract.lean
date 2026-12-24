import Finite
namespace Stack
variable {n k : Nat} (G : Graph (Fin n)) [dec : DecidableRel G.adj]
    (pin : Fin k → Fin n) (a : Fin k → C)
abbrev Table (n : Nat) := List (Fin n × C)

def prune (t : Table n) : Table n :=
  t.filter fun (v,x) => decide ((∀ i, pin i = v → a i = x) ∧
    ∀ u, G.adj u v → ∃ y : C, (u,y) ∈ t ∧ y ≠ x)

def run : Nat → Table n → Table n
  | 0,t => t
  | i+1,t => run i (prune G pin a t)

theorem fixed {i : Nat} {t : Table n} (size : t.length ≤ i) :
    prune G pin a (run G pin a i t) = run G pin a i t := by
  induction i generalizing t with
  | zero =>
    have e : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e,run,prune]
  | succ i ih =>
    rw [run]
    have sub : (prune G pin a t).Sublist t := List.filter_sublist
    have h := sub.length_le
    by_cases eq : (prune G pin a t).length = t.length
    · have e := sub.eq_of_length eq
      have loop : ∀ j, run G pin a j t = t := by
        intro j; induction j with
        | zero => rfl
        | succ j hj => rw [run,e,hj]
      rw [e,loop,e]
    exact ih (by omega)

def result : Table n := run G pin a (n*3) ((finDeck n).prod (finDeck 3)).xs

def dead : Bool := decide (∃ v : Fin n, ∀ x : C, (v,x) ∉ result G pin a)

theorem detects : dead G pin a = true ↔ ¬ Stable G pin a := by
  rw [dead,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv⟩ ⟨D,L,p⟩
    have keep : ∀ i t, (∀ u x, D.has u x → (u,x) ∈ t) →
        ∀ u x, D.has u x → (u,x) ∈ run G pin a i t := by
      intro i; induction i with
      | zero => exact fun _ h => h
      | succ i ih =>
        intro t h
        apply ih
        intro u x hx
        refine List.mem_filter.mpr ⟨h u x hx,decide_eq_true ?_⟩
        constructor
        · rintro j rfl; exact ((uniqueCol _ _ _).mp (p j) x hx).symm
        · intro b e
          apply Classical.byContradiction
          intro bad
          have sing : D.col b = some x := (uniqueCol _ _ _).mpr
            (fun y hy => Classical.byContradiction (fun ne => bad ⟨y,h b y hy,ne⟩))
          exact (L b u e).1 _ sing hx
    obtain ⟨x,hx⟩ := D.live v
    exact hv x (keep _ _ (fun u y _ => ((finDeck n).prod (finDeck 3)).full (u,y)) v x hx)
  · intro h
    apply Classical.byContradiction
    intro no
    let D : Domains (Fin n) := ⟨fun v x => (v,x) ∈ result G pin a,
      fun v => Classical.byContradiction (fun hn => no ⟨v,fun x hx => hn ⟨x,hx⟩⟩)⟩
    have eq : prune G pin a (result G pin a) = result G pin a :=
      fixed G pin a (Nat.le_of_eq (((finDeck n).prod (finDeck 3)).size))
    have rule (v : Fin n) (x : C) (hx : D.has v x) :
        (∀ i, pin i = v → a i = x) ∧ ∀ u, G.adj u v → ∃ y, D.has u y ∧ y ≠ x := by
      have p : (v,x) ∈ prune G pin a (result G pin a) := eq.symm ▸ hx
      exact of_decide_eq_true (List.mem_filter.mp p).2
    have dir (u v) (e : G.adj u v) (x) (sx : D.col u = some x) (hx : D.has v x) : False := by
      obtain ⟨y,hy,ne⟩ := (rule v x hx).2 u e
      exact ne ((uniqueCol _ _ _).mp sx y hy)
    exact h ⟨D,fun u v e => ⟨dir u v e,dir v u (G.symm e)⟩,
      fun i => (uniqueCol _ _ _).mpr (fun x hx => ((rule _ _ hx).1 i rfl).symm)⟩

-- Use only the selected prefix of terminals, not every vertex of an oversized set.
def extract := ((finDeck 3).pow k).xs.find? (dead G pin)

theorem search (h : ∃ a, ¬ Stable G pin a) :
    ∃ a, extract G pin = some a ∧ ¬ Stable G pin a := by
  cases e : extract G pin with
  | none =>
    obtain ⟨b,hb⟩ := h
    exact (List.find?_eq_none.mp e b (((finDeck 3).pow k).full b)
      ((detects G pin b).mpr hb)).elim
  | some b => exact ⟨b,rfl,(detects G pin b).mp (List.find?_some e)⟩

theorem extraction {m r : Nat} {l : Nat → Nat} (pos : 0 < m)
    (cost : Budget m r l) (fit : K m l r ≤ k) (small : n*2 < 2^(m*r)) :
    ∃ a, extract G pin = some a ∧ ¬ Stable G pin a :=
  search G pin (forbidden G (finDeck n) pin pos cost fit small)

theorem candidates {b z : Nat} (hk : k ≤ z*b) (hn : 2^z ≤ n) :
    ((finDeck 3).pow k).xs.length ≤ n^(2*b) := by
  rw [Deck.size]
  have h := Nat.le_trans (Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) k)
    (Nat.pow_le_pow_right (by decide : 0 < 2^2) hk)
  rw [← Nat.pow_mul,show 2*(z*b) = z*(2*b) by grind,Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.pow_le_pow_left hn _)

#print axioms extraction
end Stack
