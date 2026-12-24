import Graph
namespace Stack

structure Local (n : Nat) (A : Type) where
  seed : A
  one : A
  two : A
  ctrl : A
  bits : Fin (n+1) → A

def Local.map {n : Nat} {A B : Type} (f : A → B) (u : Local n A) : Local n B :=
  ⟨f u.seed, f u.one, f u.two, f u.ctrl, f ∘ u.bits⟩

variable {V Ω : Type} {m l : Nat} {M : Model V Ω} {d : Fin (m+1) → V} {s : Local l V}
abbrev Setting (m : Nat) := Fin (m+1) → C
def Works (M : Model V Ω) (d : Fin (m+1) → V) (s : Local l V) :=
  ∀ (a : Setting m) (b : Local l C), ∃ w, M.col w ∘ d = some ∘ a ∧ Local.map (M.col w) s = Local.map some b

def flag (M : Model V Ω) (s : Local l V) (v : Word l) := wire M s.bits v false s.ctrl
def raw (M : Model V Ω) (d : Fin (m+1) → V) (s : Local l V) (u : Word m) :=
  M.join (M.join (wire M d u false s.seed) s.one) s.two
def probe (M : Model V Ω) (d : Fin (m+1) → V) (s : Local l V) (u : Word m) (v : Word l) :=
  M.join (raw M d s u) (flag M s v)
def T (b : C) (z : Setting l) (x i j : C) : Local l C := ⟨x,i,j,b,z⟩
def base (j : Fin m) := fun i : Fin (m+1) => paint 0 1 2 j.val i.val
def seedOf (p : Bool) : C := if p then 1 else 2
def endOf (q : Bool) : C := if q then 0 else 2
def Loaded (M : Model V Ω) (d : Fin (m+1) → V) (s : Local l V)
    (j : Fin m) (b : Local l C) (w : Ω) :=
    M.col w ∘ d = some ∘ base j ∧ Local.map (M.col w) s = Local.map some b

theorem dataFree (h : Works M d s) : Free M d s.seed := by
  intro a x
  obtain ⟨w,e,f⟩ := h a (T 0 (fun _ => 0) x 0 0)
  exact ⟨w,congrFun e,congrArg Local.seed f⟩

theorem ctrlFree (h : Works M d s) : Free M s.bits s.ctrl := by
  intro a x
  obtain ⟨w,e,f⟩ := h (fun _ => 0) (T x a 0 0 0)
  exact ⟨w,congrFun (congrArg Local.bits f),congrArg Local.ctrl f⟩

theorem wireAt (h : Works M d s) (j : Fin m) (u : Word m) {w : Ω}
    (hd : M.col w ∘ d = some ∘ base j) (hs : M.col w s.seed = some (seedOf (prev u false j))) :
    M.col w (wire M d u false s.seed) = some (endOf (u j)) := by
  rw [pivot M (dataFree h) u false j (a:=0) (b:=1) (c:=2)
    (by decide) (by decide) (by decide) (congrFun hd) hs]
  cases u j <;> rfl

theorem rawAt (h : Works M d s) {j : Fin m} (u : Word m) {b : Local l C} {w : Ω}
    (L : Loaded M d s j b w) (hs : b.seed = seedOf (prev u false j))
    (n1 : endOf (u j) ≠ b.one) (n2 : other (endOf (u j)) b.one ≠ b.two) :
    M.col w (raw M d s u) = some (other (other (endOf (u j)) b.one) b.two) := by
  let y := wire M d u false s.seed
  have E : ∃ z c, M.col z y = some c ∧ M.col z s.one = some c := by
    obtain ⟨z,e,f⟩ := h (base j) {b with one := endOf (u j)}
    exact ⟨z,_,wireAt h j u e ((congrArg Local.seed f).trans (congrArg some hs)),congrArg Local.one f⟩

  have A : ∀ z, M.col z ∘ d = some ∘ base j → M.col z s.seed = some b.seed → M.col z s.one = some b.one →
      M.col z (M.join y s.one) = some (other (endOf (u j)) b.one) :=
    fun _ e r t => M.force E (wireAt h j u e (r.trans (congrArg some hs))) t n1
  obtain ⟨z,e,f⟩ := h (base j) {b with two := other (endOf (u j)) b.one}



  exact M.force ⟨z,_,A z e (congrArg Local.seed f) (congrArg Local.one f),congrArg Local.two f⟩ (A w L.1 (congrArg Local.seed L.2) (congrArg Local.one L.2))
    (congrArg Local.two L.2) n2

def constBits (l : Nat) (c : C) : Setting l := fun _ => if c = 0 then 1 else 0
theorem ctrlAt (h : Works M d s) (v : Word l) {w : Ω} (c : C)
    (b : Local l C) (L : Local.map (M.col w) s = Local.map some b) (e : b.ctrl = c)
    (f : b.bits = constBits l c) : M.col w (flag M s v) = some c := by
  have hb : M.col w ∘ s.bits = some ∘ constBits l c := (congrArg Local.bits L).trans (congrArg (fun g => some ∘ g) f)
  exact uniform M (ctrlFree h) v false (a:=if c = 0 then 1 else 0) (congrFun hb)
    ((congrArg Local.ctrl L).trans (congrArg some e)) (by by_cases hc : c = 0; simp [hc]; simp [hc])

theorem steer : ∀ x y : C, ∃ a b : C, x ≠ a ∧ other x a ≠ b ∧ other (other x a) b = y := by decide
theorem finish (h : Works M d s) {j : Fin m} (u : Word m) (v : Word l)
    {w : Ω} {a b : C} (H : M.col w (raw M d s u) = some a)
    (F : M.col w (flag M s v) = some b) (ne : a ≠ b) :
    M.col w (probe M d s u v) = some (other a b) := by
  obtain ⟨e,f,i,k,t⟩ := steer (endOf (u j)) a
  let B := T a (constBits l a) (seedOf (prev u false j)) e f
  obtain ⟨z,r,s'⟩ := h (base j) B
  have Hr := rawAt h (j:=j) u (b:=B) ⟨r,s'⟩ rfl i k
  have Hf := ctrlAt h v a B s' rfl rfl
  exact M.force ⟨z,a,Hr.trans (congrArg some t),Hf⟩ H F ne

def Out (M : Model V Ω) (d : Fin (m+1) → V) (s : Local l V) (j : Fin m)
    (u : Word m) (v : Word l) (b : Local l C) (x : C) :=
  ∀ w, Loaded M d s j b w → M.col w (probe M d s u v) = some x

theorem common (h : Works M d s) (j : Fin m) (v : Word l) (p q : Bool) (x : C) :
    ∃ b, ∀ u, prev u false j = p → u j = q → Out M d s j u v b x := by
  obtain ⟨a,c,ne,t⟩ := (show ∀ x : C, ∃ a c, a ≠ c ∧ other a c = x by decide) x
  obtain ⟨e,f,i,k,t'⟩ := steer (endOf q) a
  let B := T c (constBits l c) (seedOf p) e f
  refine ⟨B,?_⟩
  rintro u rfl rfl w L
  have H := rawAt h u L rfl i k
  rw [← t]
  exact finish h (j:=j) u v (H.trans (congrArg some t')) (ctrlAt h v c B L.2 rfl rfl) ne

def mark (q : Bool) : C := if q then 2 else 0
theorem separate (h : Works M d s) (j : Fin m) (v : Word l) (p : Bool) :
    ∃ b, ∀ u, prev u false j = p → Out M d s j u v b (mark (u j)) := by
  let B := T 1 (constBits l 1) (seedOf p) 1 1
  refine ⟨B,?_⟩
  intro u eq w L
  have H := rawAt h u L (by simp [B,T,eq]) (by change endOf (u j) ≠ 1; cases u j <;> decide)
    (by change other (endOf (u j)) 1 ≠ 1; cases u j <;> decide)
  have F := ctrlAt h v 1 B L.2 rfl rfl
  have n : other (other (endOf (u j)) 1) 1 ≠ 1 := by cases u j <;> decide
  rw [finish h (j:=j) u v H F n]
  change some (other (other (other (endOf (u j)) 1) 1) 1) = _
  cases u j <;> decide

theorem double (h : Works M d s) (j : Fin m) (u : Word m) {v v' : Word l}
    (ne : v ≠ v') {a b : C} (ab : a ≠ b) :
    ∃ z, Out M d s j u v z a ∧ Out M d s j u v' z b := by
  obtain ⟨r,hr,he⟩ := split ne
  obtain ⟨p,q,pq,x,y⟩ : ∃ p q : C, p ≠ q ∧ (if v r then p else q) = b ∧
      (if v' r then p else q) = a := by
    cases hv : v r <;> cases hv' : v' r <;> simp [hv,hv'] at hr ⊢
    · exact ⟨a,b,ab,rfl,rfl⟩
    · exact ab.symm
  obtain ⟨e,f,i,k,t⟩ := steer (endOf (u j)) (other a b)
  let D : Setting l := fun z => paint p (other p q) q r.val z.val
  let B := T (if prev v false r then other p q else q) D (seedOf (prev u false j)) e f
  have F : ∀ (v₀ : Word l) y, prev v₀ false r = prev v false r →
      (if v₀ r then p else q) = y → ∀ z, Loaded M d s j B z → M.col z (flag M s v₀) = some y := by
    intro v₀ y E H z L
    have hc : M.col z s.ctrl = some (if prev v₀ false r then other p q else q) := by
      rw [E]; exact congrArg Local.ctrl L.2
    have hb : M.col z ∘ s.bits = some ∘ D := congrArg Local.bits L.2
    unfold flag
    rw [pivot M (ctrlFree h) v₀ false r (diff p q pq).1.symm pq (diff p q pq).2
      (congrFun hb) hc, ← H]
    cases v₀ r <;> rfl
  refine ⟨B,?_,?_⟩
  · intro z L
    exact (finish h (j:=j) u v ((rawAt h u L rfl i k).trans (congrArg some t))
      (F v b rfl x z L) (diff a b ab).2).trans
      (congrArg some (third _ _ _ (diff a b ab).2 (diff a b ab).1.symm ab).symm)
  · intro z L
    exact (finish h (j:=j) u v' ((rawAt h u L rfl i k).trans (congrArg some t))
      (F v' a (prev_eq he).symm y z L) (diff a b ab).1).trans (congrArg some (flip a b ab).2)
end Stack
