import Layer
namespace Stack
abbrev Hist (m : Nat) := Nat → Word m
abbrev Sched (l : Nat → Nat) := ∀ i, Word (l i)
abbrev Plan (l : Nat → Nat) := ∀ i, Local (l i) C

structure Net {V Ω : Type} (M : Model V Ω) (m r : Nat) (l : Nat → Nat) where
  d : Fin (m+1) → V
  y : V
  a : ∀ i, Local (l i) V
  prescribe : ∀ (z : Setting m) (x : C) (b : Plan l), ∃ w,
    M.col w ∘ d = some ∘ z ∧ M.col w y = some x ∧ ∀ i, i < r → Local.map (M.col w) (a i) = Local.map some (b i)

variable {V Ω : Type} {m r : Nat} {l : Nat → Nat} {M : Model V Ω}
variable (N : Net M m r l)
def blank (l : Nat → Nat) : Plan l := fun i => T 0 (constBits (l i) 0) 0 0 0
def put (b : Plan l) (i : Nat) (x : Local (l i) C) : Plan l :=
  fun j => if e : i = j then e ▸ x else b j
@[simp] theorem same (b : Plan l) (i : Nat) (x : Local (l i) C) : put b i x i = x := by simp [put]
theorem before (b : Plan l) {i j : Nat} (x : Local (l i) C) (e : j < i) :
    put b i x j = b j := by simp [put,Nat.ne_of_gt e]

theorem Net.works {i} (hi : i < r) : Works M N.d (N.a i) := by
  intro z b
  obtain ⟨w,e,_,t⟩ := N.prescribe z 0 (put (blank l) i b)
  exact ⟨w,e,by simpa using t i hi⟩

def B (U : Hist m) (p : Sched l) (i : Nat) := probe M N.d (N.a i) (U i) (p i)
def Y (U : Hist m) (p : Sched l) : Nat → V
 | 0 => N.y
 | i+1 => M.join (Y U p i) (B N U p i)

def Given (j : Fin m) (x : C) (b : Plan l) (n : Nat) (w : Ω) :=
  M.col w ∘ N.d = some ∘ base j ∧ M.col w N.y = some x ∧
  ∀ i, i < n → Local.map (M.col w) (N.a i) = Local.map some (b i)

variable {N} {j : Fin m} {x : C} {b : Plan l} {n : Nat} {w : Ω}
theorem Given.left {z : Local (l n) C} (h : Given N j x (put b n z) (n+1) w) :
    Given N j x b n w := by
  exact ⟨h.1,h.2.1,fun i e => (h.2.2 i (by omega)).trans (congrArg (Local.map some) (before b z e))⟩
theorem Given.right {z : Local (l n) C} (h : Given N j x (put b n z) (n+1) w) :
    Loaded M N.d (N.a n) j z w :=
  ⟨h.1,(h.2.2 n (by omega)).trans (congrArg (Local.map some) (same b n z))⟩
theorem Net.realize (N : Net M m r l) (j : Fin m) (x : C) (b : Plan l)
    {n : Nat} (e : n ≤ r) : ∃ w, Given N j x b n w := by
  obtain ⟨w,hd,hy,ha⟩ := N.prescribe (base j) x b
  exact ⟨w,hd,hy,fun i hi => ha i (by omega)⟩

-- A paired trajectory records only the decisions the two probes have to share.
inductive Trace (U W : Hist m) (j : Fin m) : Nat → C → C → Prop where
 | start (x : C) : Trace U W j 0 x x
 | step {i x y a b} : Trace U W j i x y →
     prev (U i) false j = prev (W i) false j →
     ((U i j = W i j ∧ a = b) ∨ (a = mark (U i j) ∧ b = mark (W i j))) →
     x ≠ a → y ≠ b → Trace U W j (i+1) (other x a) (other y b)

theorem back (c : C) : ∃ x a, x ≠ a ∧ other x a = c :=
  (show ∀ c : C, ∃ x a, x ≠ a ∧ other x a = c by decide) c

theorem parallel {U W : Hist m} (e : ∀ i, i < n →
    prev (U i) false j = prev (W i) false j ∧ U i j = W i j) (c : C) :
    Trace U W j n c c := by
  induction n generalizing c with
  | zero => exact .start _
  | succ n ih =>
    obtain ⟨x,a,ne,t⟩ := back c
    rw [← t]
    exact .step (ih (fun i h => e i (by omega)) x) (e n (by omega)).1
      (.inl ⟨(e n (by omega)).2,rfl⟩) ne ne

variable (N)
theorem stackEdge (U : Hist m) (p : Sched l) (j : Fin m) {i} (hi : i < r) :
    ∀ w, Link (M.dom w) (Y N U p (i+1)) (Y N U p i) ∧
         Link (M.dom w) (Y N U p (i+1)) (B N U p i) := by
  have aux : ∀ k, k ≤ i → ∀ c : C, ∃ x b, ∀ w, Given N j x b k w →
      M.col w (Y N U p k) = some c := by
    intro k
    induction k with
    | zero => exact fun _ c => ⟨c,blank l,fun _ h => h.2.1⟩
    | succ k ih =>
      intro hk c
      obtain ⟨z,a,ne,t⟩ := back c
      obtain ⟨x,b,P⟩ := ih (by omega) z
      have L : ∀ f, ∃ d, Out M N.d (N.a k) j (U k) (p k) d f := by
        intro f
        obtain ⟨d,D⟩ := common (N.works (i:=k) (by omega)) j (p k) (prev (U k) false j) (U k j) f
        exact ⟨d,D _ rfl rfl⟩
      obtain ⟨d,D⟩ := L z
      obtain ⟨v,vh⟩ := N.realize j x (put b k d) (n:=k+1) (by omega)
      obtain ⟨f,F⟩ := L a
      refine ⟨x,put b k f,?_⟩
      intro w hw
      rw [Y,← t]
      exact M.force ⟨v,_,P v vh.left,D v vh.right⟩ (P w hw.left) (F w hw.right) ne
  have pair : ∀ f : C, ∃ w, M.col w (Y N U p i) = some (0 : C) ∧ M.col w (B N U p i) = some f := by
    intro f
    obtain ⟨x,b,P⟩ := aux i (by omega) 0
    obtain ⟨d,D⟩ := common (N.works hi) j (p i) (prev (U i) false j) (U i j) f
    obtain ⟨v,vh⟩ := N.realize j x (put b i d) (n:=i+1) hi
    exact ⟨v,P v vh.left,D _ rfl rfl v vh.right⟩
  obtain ⟨v,h,g⟩ := pair 0
  obtain ⟨u,e,f⟩ := pair 1
  rw [Y]
  exact M.edge ⟨v,_,h,g⟩ ⟨u,by change M.col u _ ≠ M.col u _; rw [e,f]; decide⟩

theorem stackForce (U : Hist m) (p : Sched l) (j : Fin m) {i} (hi : i < r)
    {w : Ω} {x a : C} (h : M.col w (Y N U p i) = some x)
    (g : M.col w (B N U p i) = some a) (e : x ≠ a) :
    M.col w (Y N U p (i+1)) = some (other x a) := by
  have L := stackEdge N U p j hi w
  exact (uniqueCol _ _ _).mpr (fun z hz => third _ _ _ e
    (fun t => L.1.2 _ h (t ▸ hz)) (fun t => L.2.2 _ g (t ▸ hz)))
end Stack
