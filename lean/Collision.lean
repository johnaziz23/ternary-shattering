import Stack
namespace Stack
variable {V Ω : Type} {m r : Nat} {l : Nat → Nat} {M : Model V Ω}
variable (N : Net M m r l)
variable {U W T : Hist m} {j : Fin m} {s : Nat} {p q : Sched l}

theorem program {z y : C} (h : Trace W T j s z y) (le : s ≤ r)
    (agree : ∀ i, i < s → p i = q i) :
    ∃ x b, ∀ w, Given N j x b s w →
      M.col w (Y N W p s) = some z ∧ M.col w (Y N T q s) = some y := by
  induction h with
  | start x => exact ⟨x,blank l,fun _ h => ⟨h.2.1,h.2.1⟩⟩
  | @step i x y a b t eq opt na nb ih =>
    obtain ⟨c,z,H⟩ := ih (by omega) (fun k e => agree k (by omega))
    have ready : ∃ d, Out M N.d (N.a i) j (W i) (p i) d a ∧ Out M N.d (N.a i) j (T i) (q i) d b := by
      rw [← agree i (by omega)]
      rcases opt with ⟨he,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨d,D⟩ := common (N.works (i:=i) le) j (p i) (prev (T i) false j) (T i j) a
        exact ⟨d,D _ eq he,D _ rfl rfl⟩
      · obtain ⟨d,D⟩ := separate (N.works (i:=i) le) j (p i) (prev (T i) false j)
        exact ⟨d,D _ eq,D _ rfl⟩
    obtain ⟨d,A,B'⟩ := ready
    refine ⟨c,put z i d,?_⟩
    intro w hw
    exact ⟨stackForce N W p j le (H w hw.left).1 (A w hw.right) na,
           stackForce N T q j le (H w hw.left).2 (B' w hw.right) nb⟩

theorem sameStart (U : Hist m) (agree : ∀ i, i < s → p i = q i) :
    Y N U p s = Y N U q s := by
  induction s with
  | zero => rfl
  | succ i ih =>
    rw [Y,Y,ih (fun t h => agree t (by omega))]
    unfold B
    rw [agree i (by omega)]

def Hit (N : Net M m r l) (U W : Hist m) (p : Sched l) (s : Nat) (j : Fin m) :=
  Y N U p r = Y N W p r ∧ U s j ≠ W s j ∧
  (∀ i, i < j → U s i = W s i) ∧ ∀ i, s < i → i < r → U i = W i

theorem suffix (hs : s < r) (j : Fin m) (U : Hist m)
    (different : ∀ i, s < i → i < r → p i ≠ q i) (a b : C) (ne : a ≠ b)
    (x : C) (d : Plan l) : ∃ w, Given N j x d (s+1) w ∧
      ∀ i, s < i → i < r → M.col w (B N U p i) = some a ∧ M.col w (B N U q i) = some b := by
  classical
  have A : ∀ i, ∃ z : Local (l i) C, s < i → i < r →
      Out M N.d (N.a i) j (U i) (p i) z a ∧ Out M N.d (N.a i) j (U i) (q i) z b := by
    intro i
    by_cases e : s < i ∧ i < r
    · obtain ⟨z,D⟩ := double (N.works e.2) j (U i) (different i e.1 e.2) ne
      exact ⟨z,fun _ _ => D⟩
    · exact ⟨d i,by intro h k; exact (e ⟨h,k⟩).elim⟩
  let z : Plan l := fun i => if s < i then Classical.choose (A i) else d i
  obtain ⟨w,E⟩ := N.realize j x z (n:=r) (by omega)
  refine ⟨w,⟨E.1,E.2.1,?_⟩,?_⟩
  · intro i hi
    simpa [z,show ¬s < i by omega] using E.2.2 i (by omega)
  · intro i hi hr
    have L : Loaded M N.d (N.a i) j (Classical.choose (A i)) w :=
      ⟨E.1,by simpa [z,hi] using E.2.2 i hr⟩
    have D := Classical.choose_spec (A i) hi hr
    exact ⟨D.1 w L,D.2 w L⟩

-- Distinct starting colours outside a constant suffix probe cannot coalesce.
theorem exclusion (hit : Hit N U W p s j) (hs : s < r)
    {w : Ω} {a c : C} (ws : M.col w (Y N W p (s+1)) = some c)
    (ac : a ≠ c) (hb : ∀ i, s < i → i < r → M.col w (B N U p i) = some a) :
    ¬ (M.dom w).has (Y N U p (s+1)) (other c a) := by
  intro bad
  have inv : ∀ i, s < i → i ≤ r →
      ∃ x, M.col w (Y N W p i) = some x ∧ x ≠ a ∧
        (M.dom w).has (Y N U p i) (other x a) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro lo hi
      by_cases h : s = i
      · subst i; exact ⟨c,ws,ac.symm,bad⟩
      have k : s < i := by omega
      obtain ⟨x,X,xa,D⟩ := ih k (by omega)
      have hw : M.col w (B N W p i) = some a := by
        unfold B; rw [← hit.2.2.2 i k hi]; exact hb i k hi
      refine ⟨_,stackForce N W p j hi X hw xa,(diff x a xa).2,?_⟩
      rw [show other (other x a) a = x from
        (third _ _ _ (diff x a xa).2 (diff x a xa).1.symm xa).symm]
      apply Classical.byContradiction
      intro hn
      have L := stackEdge N U p j hi w
      have forced : M.col w (Y N U p (i+1)) = some (other x a) :=
        (uniqueCol _ _ _).mpr (fun z hz => third _ _ _ xa
          (fun e => hn (e ▸ hz)) (fun e => L.2.2 a (hb i k hi) (e ▸ hz)))
      exact L.1.1 _ forced D
  obtain ⟨x,X,xa,D⟩ := inv r hs (by omega)
  rw [hit.1] at D
  exact (diff x a xa).1 ((uniqueCol _ _ _).mp X _ D)

theorem collision (hs : s < r) (first : Hit N U W p s j) (second : Hit N U T q s j)
    (before : ∀ i, i ≤ s → p i = q i) (after : ∀ i, s < i → i < r → p i ≠ q i)
    (tr : Trace W T j s 1 1) : False := by
  obtain ⟨x,d,D⟩ := program N tr (p:=p) (q:=q) (by omega) (fun i h => before i (by omega))
  obtain ⟨z,A⟩ := separate (N.works hs) j (p s) (prev (U s) false j)
  let c := mark (U s j)
  let a := mark (W s j)
  have k : c ≠ 1 ∧ c ≠ a ∧ a ≠ 1 ∧ other 1 a = c ∧ mark (T s j) = a := by
    have H : ∀ u v t : Bool, u ≠ v → u ≠ t → mark u ≠ 1 ∧ mark u ≠ mark v ∧
        mark v ≠ 1 ∧ other 1 (mark v) = mark u ∧ mark t = mark v := by decide
    exact H _ _ _ first.2.1 second.2.1
  obtain ⟨w,L,S⟩ := suffix N hs j U after 1 a k.2.2.1.symm x (put d s z)
  have Wc := stackForce N W p j hs (D w L.left).1
    (A _ (prev_eq first.2.2.1).symm w L.right) k.2.2.1.symm
  have F : M.col w (B N T q s) = some a := by
    unfold B; rw [← before s (by omega)]
    exact (A _ (prev_eq second.2.2.1).symm w L.right).trans (congrArg some k.2.2.2.2)
  have Tc := stackForce N T q j hs (D w L.left).2 F k.2.2.1.symm
  have l1 := exclusion N first hs (Wc.trans (congrArg some k.2.2.2.1)) k.1.symm (fun i e f => (S i e f).1)
  have l2 := exclusion N second hs (Tc.trans (congrArg some k.2.2.2.1)) k.2.1.symm (fun i e f => (S i e f).2)
  rw [← sameStart N U (s:=s+1) (p:=p) (q:=q) (fun i h => before i (by omega))] at l2
  obtain ⟨z,hz⟩ := (M.dom w).live (Y N U p (s+1))
  have l3 : z ≠ c := fun ez => (stackEdge N U p j hs w).2.2 c (A _ rfl w L.right) (ez ▸ hz)
  exact (show ∀ z c a : C, c ≠ 1 → c ≠ a → a ≠ 1 → z ≠ other c 1 → z ≠ other c a → z ≠ c → False
    by decide) z c a k.1 k.2.1 k.2.2.1 (fun e => l1 (e ▸ hz)) (fun e => l2 (e ▸ hz)) l3
end Stack
