import Deck
import Orbit
namespace Stack
def R (s : Nat) := 2^s * (2^(s%9) * 77^(s/9))
def recDeck (s : Nat) : Deck (Record s) (R s) :=
  (boolDeck.pow s).prod ((boolDeck.pow (s%9)).prod
    (show Deck (Fin (s/9) → Fin Shattering.rows.length) (77^(s/9)) from
      (finDeck Shattering.rows.length).pow (s/9)))

theorem schedDeck {r : Nat} (l : Nat → Nat) :
    ∃ n, 0 < n ∧ Nonempty (Deck (Schedule l r) n) := by
  induction r generalizing l with
  | zero => exact ⟨1,by decide,⟨emptyPi _⟩⟩
  | succ r ih =>
    obtain ⟨n,h,⟨a⟩⟩ := ih (fun i => l (i+1))
    exact ⟨_,Nat.mul_pos (Nat.pow_pos (show 0 < 2 by decide)) h,
      ⟨piNext (D:=fun i : Fin (r+1) => Word (l i.val)) (boolDeck.pow (l 0)) a⟩⟩

variable {V Ω : Type} {m r n : Nat} {l : Nat → Nat} {M : Model V Ω} (N : Net M m r l)
def Budget (m r : Nat) (l : Nat → Nat) :=
  (∀ i k, i ≤ k → k < r → l i ≤ l k) ∧
  ∀ s, s < r-1 → m*R s*(r-1)*2 ≤ 2^l (s+1)

abbrev Input (m r : Nat) (l : Nat → Nat) := Board m r × Schedule l r
def Bad (u : Input m r l) :=
  ∃ W, u.1 ≠ W ∧ endpt N u.2 u.1 = endpt N u.2 W

open Classical in
theorem half {k} (pos : 0 < m) (D : Deck (Input m r l) k) (cost : Budget m r l) :
    tally D.xs (Bad N)*2 ≤ k := by
  let Q := fun (s : Fin (r-1)) (u : Input m r l) =>
    ∃ j c, failure N u.1 u.2 s.val j c
  have H : ∀ u, Bad N u → ∃ s ∈ List.finRange (r-1), Q s u := by
    rintro u ⟨W,ne,e⟩
    obtain ⟨i,h⟩ := findSplit N ne e
    exact ⟨i,List.mem_finRange i,h⟩
  have cap : ∀ s : Fin (r-1), tally D.xs (Q s) * ((r-1)*2) ≤ k := by
    intro s
    let J := (finDeck m).prod (recDeck s.val)
    let P := fun (y : Fin m × Record s.val) (u : Input m r l) =>
      failure N u.1 u.2 s.val y.1 y.2
    have K : ∀ y ∈ J.xs, tally D.xs (P y)*2^l (s.val+1) ≤ k := by
      intro y _
      let f := fun u => decide (P y u)
      let W := boolDeck.pow (l (s.val+1))
      let F : Input m r l × Word (l (s.val+1)) → Input m r l :=
        fun z => (z.1.1,shift s.val z.1.2 z.2)
      have inj : ∀ x ∈ cross (D.xs.filter f) W.xs, ∀ z ∈ cross (D.xs.filter f) W.xs,
          F x = F z → x = z := by
        rintro ⟨⟨U,p⟩,a⟩ hx ⟨⟨T,q⟩,b⟩ hz e
        have E : U = T := congrArg Prod.fst e
        subst T
        have hp : P y (U,p) := of_decide_eq_true (List.mem_filter.mp (member.mp hx).1).2
        have hq : P y (U,q) := of_decide_eq_true (List.mem_filter.mp (member.mp hz).1).2
        obtain ⟨rfl,rfl⟩ := orbit N cost.1 U s y.1 y.2 (p:=p) (q:=q)
          (a:=a) (b:=b) hp hq (congrArg Prod.snd e)
        rfl
      have L := bound (crossND (List.Pairwise.filter f D.uniq) W.uniq) D F inj
      rw [sizeCross,W.size] at L
      exact L
    have A := union D.xs J.xs (Q s) P (by
      rintro u ⟨j,c,e⟩
      exact ⟨(j,c),J.full _,e⟩) _ _ K
    rw [J.size] at A
    have E := Nat.le_trans (Nat.mul_le_mul_left (tally D.xs (Q s)) (cost.2 _ s.isLt)) A
    rw [Nat.mul_assoc (m*R s.val),Nat.mul_left_comm] at E
    exact Nat.le_of_mul_le_mul_left E (Nat.mul_pos pos
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))))
  have T := union D.xs _ (Bad N) Q H ((r-1)*2) k (fun s _ => cap s)
  rw [List.length_finRange,Nat.mul_left_comm] at T
  by_cases e : 0 < r-1
  · exact Nat.le_of_mul_le_mul_left T e
  · have z : tally D.xs (Bad N) = 0 := by
      unfold tally; rw [← List.countP_eq_length_filter,List.countP_eq_zero]
      intro u _ h
      obtain ⟨s,_⟩ := H u (of_decide_eq_true h)
      exact e (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)
    omega

open Classical in
theorem count (N : Net M m r l) (verts : Deck V n) (cost : Budget m r l) (pos : 0 < m) :
    2^(m*r) ≤ n*2 := by
  obtain ⟨k,hk,⟨S⟩⟩ := schedDeck (r:=r) l
  let D := ((boolDeck.pow m).pow r).prod S
  have b := half N pos D cost
  let f := fun u => decide (Bad N u)
  let F := fun u : Input m r l => (endpt N u.2 u.1,u.2)
  let xs := D.xs.filter (fun u => !f u)
  have hinj : ∀ x ∈ xs, ∀ y ∈ xs, F x = F y → x = y := by
    rintro ⟨U,p⟩ hx ⟨W,q⟩ _ e
    have eq : p = q := congrArg Prod.snd e
    subst q
    by_cases t : U = W
    · rw [t]
    have bad : Bad N (U,p) := ⟨W,t,congrArg Prod.fst e⟩
    have g := (List.mem_filter.mp hx).2
    simp [f,bad] at g
  have good := bound (List.Pairwise.filter _ D.uniq) (verts.prod S) F hinj
  have tot := (List.filter_append_perm f D.xs).length_eq
  rw [List.length_append,D.size] at tot
  change tally D.xs (Bad N) + xs.length = _ at tot
  change xs.length ≤ _ at good
  rw [Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [Nat.mul_right_comm n]
  omega
#print axioms count
end Stack
