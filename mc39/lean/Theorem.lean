import Recursive
namespace MC
open Stack (Deck finDeck)
variable {n k d : Nat}

-- Unrestricted diameter-at-most-two graph on n labelled vertices.
theorem recursiveBound (G : Graph (Fin n)) (p : Fin k → Fin n)
    (h : Shattered G p) (hk : 2+44*d ≤ k) :
    2^(8^d) ≤ n^(2^d) ∧ 2^(4^d) ≤ n := by
  have hk0 : 0 < k := by omega
  let q : Nat → Fin n := fun i => p (if hi : i < k then ⟨i,hi⟩ else ⟨0,hk0⟩)
  have l : Live G q (2+44*d) := by
    intro a
    obtain ⟨f,hf,e⟩ := h (fun i => a i.val)
    refine ⟨f,hf,?_⟩
    intro i hi
    have lt : i < k := by omega
    simpa only [q,dif_pos lt] using e ⟨i,lt⟩
  have u := count (finDeck n) d l
  refine ⟨u,?_⟩
  have e : (2^(4^d))^(2^d) = 2^(8^d) := by
    rw [← Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.le_of_not_lt (fun lt => (Nat.not_lt_of_ge u)
    (e ▸ Nat.pow_lt_pow_left lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)))))

theorem upper (G : Graph (Fin n)) (p : Fin k → Fin n)
    (h : Shattered G p) (hn : 2 ≤ n) :
    k < 46 + 22 * n.log2.log2 := by
  by_cases hk : k < 2
  · omega
  let r := (k-2)/44
  have w := (recursiveBound (d:=r) G p h (by unfold r; omega)).2
  have u := (Nat.le_log2 (by omega : n ≠ 0)).mpr w
  have a : 2^(2*r) ≤ n.log2 := by rw [Nat.pow_mul]; exact u
  have b : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
  have v := (Nat.le_log2 (by omega : n.log2 ≠ 0)).mpr a
  unfold r at v
  omega

-- Conversely, realise k pins at every sufficiently large exact order.
def Achievable (n k : Nat) : Prop :=
  ∃ (G : Graph (Fin n)) (p : Fin k → Fin n), (∀ v, ¬ G.adj v v) ∧ Shattered G p

theorem enumerate {A : Type} {t : Nat} (D : Deck A t) (h : t ≤ n) (a : A) :
    ∃ e : Fin n → A, ∀ x, ∃ i, e i = x := by
  refine ⟨fun i => if hi : i.val < D.xs.length then D.xs.get ⟨i.val,hi⟩ else a, ?_⟩
  intro x
  obtain ⟨i,w⟩ := List.get_of_mem (D.full x)
  refine ⟨⟨i.val,by have := i.isLt; have := D.size; omega⟩,?_⟩
  exact (dif_pos i.isLt).trans w

theorem converse (h : 3^(3^k) ≤ n) : Achievable n k := by
  obtain ⟨u,hu⟩ := enumerate ((finDeck 3).pow k) (Nat.le_refl _) (fun _ => 0)
  obtain ⟨e,he⟩ := enumerate ((finDeck 3).pow (3^k)) h (fun _ => 0)
  let A := fun x y => ∀ i, e x i ≠ e y i
  have aux : ∀ a b : C, ∃ c : C, c ≠ a ∧ c ≠ b := by decide
  have pair (x y : Fin n) : ∃ z, A z x ∧ A z y := by
    obtain ⟨z,hz⟩ := he (fun i => (aux (e x i) (e y i)).choose)
    exact ⟨z,by rw [show A z x = (∀ i, e z i ≠ e x i) from rfl,hz]
                exact fun i => (aux _ _).choose_spec.1,
             by unfold A; rw [hz]; exact fun i => (aux _ _).choose_spec.2⟩
  let G : Graph (Fin n) := ⟨A,fun w i => (w i).symm,fun {_ _} _ _ => pair _ _⟩
  let p := fun j : Fin k => (he (fun i => u i j)).choose
  refine ⟨G,p,fun _ w => w ⟨0,Nat.pow_pos (by decide)⟩ rfl,?_⟩
  intro a
  obtain ⟨i,hi⟩ := hu a
  refine ⟨fun x => e x i,fun _ _ w => w i,?_⟩
  intro j
  change e (p j) i = a j
  unfold p
  rw [(he (fun z => u z j)).choose_spec]
  exact congrFun hi j

theorem sandwich (hn : 4 ≤ n) :
    Achievable n ((n.log2.log2-1)/2) ∧
    ∀ k, Achievable n k → k < 46 + 22*n.log2.log2 := by
  refine ⟨converse ?_,?_⟩
  · have a : 2 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
    have b : 1 ≤ n.log2.log2 := (Nat.le_log2 (by omega)).mpr a
    let s := (n.log2.log2-1)/2
    have t : 3^s ≤ 2^(2*s) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have e : 2*3^s ≤ n.log2 := by
      apply Nat.le_trans (Nat.mul_le_mul_left 2 t)
      rw [← Nat.pow_succ']
      apply Nat.le_trans _ (Nat.log2_self_le (by omega : n.log2 ≠ 0))
      exact Nat.pow_le_pow_right (by decide) (by unfold s; omega)
    apply Nat.le_trans (Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) (3^s))
    rw [← Nat.pow_mul]
    exact (Nat.le_log2 (by omega : n ≠ 0)).mp e
  · rintro k ⟨G,p,_,h⟩
    exact upper G p h (by omega)

#print axioms MC.recursiveBound
#print axioms MC.upper
#print axioms MC.converse
#print axioms MC.sandwich
