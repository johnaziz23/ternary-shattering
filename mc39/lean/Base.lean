import Init
namespace MC
abbrev C := Fin 3
structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  diam : ∀ {u v}, u ≠ v → ¬adj u v → ∃ z, adj z u ∧ adj z v

variable {V : Type} {G : Graph V}
def Proper (G : Graph V) (f : V → C) := ∀ u v, G.adj u v → f u ≠ f v
def Shattered {I : Type} (G : Graph V) (p : I → V) :=
  ∀ a : I → C, ∃ f, Proper G f ∧ ∀ i, f (p i) = a i

noncomputable def J (G : Graph V) (x y : V) : V := by
  classical
  exact if h : ∃ z, G.adj z x ∧ G.adj z y then h.choose else x

def Gate (G : Graph V) (x y : V) := G.adj (J G x y) x ∧ G.adj (J G x y) y
theorem legal {x y : V} (a : ∃ f, Proper G f ∧ f x = f y)
    (b : ∃ f, Proper G f ∧ f x ≠ f y) : Gate G x y := by
  obtain ⟨f,h,e⟩ := a
  obtain ⟨g,_,d⟩ := b
  have w := G.diam (show x ≠ y from fun eq => d (congrArg g eq)) (fun t => h _ _ t e)
  unfold Gate J
  rw [dif_pos w]
  exact w.choose_spec

variable {p : Nat → V} {n k : Nat} {P Q : (V → C) → Prop}
def Can (G : Graph V) (p : Nat → V) (n : Nat) (P : (V → C) → Prop) :=
  ∃ a : Nat → C, ∀ f, Proper G f → (∀ i, i < n → f (p i) = a i) → P f
def Live (G : Graph V) (p : Nat → V) (n : Nat) :=
  ∀ a : Nat → C, ∃ f, Proper G f ∧ ∀ i, i < n → f (p i) = a i

theorem Live.down (l : Live G p n) (e : k ≤ n) : Live G p k := by
  intro a
  obtain ⟨f,h,r⟩ := l a
  exact ⟨f,h,fun i hi => r i (Nat.lt_of_lt_of_le hi e)⟩
theorem Can.realize (h : Can G p n P) (l : Live G p n) : ∃ f, Proper G f ∧ P f := by
  obtain ⟨a,r⟩ := h
  obtain ⟨f,hf,w⟩ := l a
  exact ⟨f,hf,r f hf w⟩
theorem Can.imp (h : Can G p n P) (w : ∀ f, Proper G f → P f → Q f) : Can G p n Q := by
  obtain ⟨a,r⟩ := h
  exact ⟨a,fun f hf e => w f hf (r f hf e)⟩
theorem Can.add (h : Can G p n P) (a : Fin k → C) :
    Can G p (n+k) (fun f => P f ∧ ∀ i : Fin k, f (p (n+i.val)) = a i) := by
  obtain ⟨b,r⟩ := h
  refine ⟨fun i => if i < n then b i else if t : i-n < k then a ⟨i-n,t⟩ else 0, ?_⟩
  intro f hf e
  constructor
  · apply r f hf
    intro i hi
    simpa [hi] using e i (by omega)
  · intro i
    rw [e _ (by omega)]
    simp
    omega

theorem Gate.out {x y : V} {f : V → C} (g : Gate G x y) (h : Proper G f) :
    f (J G x y) ≠ f x ∧ f (J G x y) ≠ f y :=
  ⟨h _ _ g.1,h _ _ g.2⟩
def B (s : Bool) : C := if s then 1 else 0
def rail (s : Bool) : C := if s then 2 else 1
