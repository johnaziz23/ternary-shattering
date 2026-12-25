import Gates
namespace MC
variable {V I A : Type} {G : Graph V} {p : Nat → V} {n : Nat}

abbrev Row (V I A : Type) := I → A → Bool → V
def Cal (G : Graph V) (p : Nat → V) (n : Nat) (x : Row V I A) :=
  ∀ t : I → Bool, Can G p n (fun f => ∀ i a s, f (x i a s) = B (t i))
def Focus (G : Graph V) (p : Nat → V) (n : Nat) (x : Row V I A)
    (j : I) (Q : (V → C) → Prop) (P : (V → C) → A → Prop) :=
  Can G p n (fun f =>
    Q f ∧ (∀ i, i ≠ j → ∀ a s, f (x i a s) = 0) ∧
    ∀ a, (∀ s, f (x j a s) = 0) ↔ P f a)

def mp (p : Nat → V) (n : Nat) (i : Fin 6) := p (n+i.val)
noncomputable def merge (G : Graph V) (p : Nat → V) (n : Nat)
    (x : Row V (I × Bool) A) : Row V I A := fun i a s =>
  M9 G (x (i,false) a s) (x (i,true) a s) (mp p n)
def switch (b : Bool) : Fin 6 → C :=
  if b then fun i => match i.val with | 0 => 1 | 1 => 1 | _ => 0
  else fun i => match i.val with | 3 => 1 | 5 => 2 | _ => 0

variable {x : Row V (I × Bool) A}
theorem routed (l : Live G p (n+6)) (h : Cal G p n x) {f : V → C}
    (hf : Proper G f) (b : Bool) (hp : ∀ i, f (mp p n i) = switch b i)
    (i : I) (a : A) (s : Bool) (hz : f (x (i,!b) a s) = 0) :
    f (merge G p n x i a s) = f (x (i,b) a s) := by
  have ok := MLegal (G:=G) (x (i,false) a s) (x (i,true) a s) (mp p n) (by
    intro c
    obtain ⟨u,hu,H,t⟩ := ((h Prod.snd).add c).realize l
    exact ⟨u,hu,H _ _ _,H _ _ _,t⟩)
  cases b
  · exact goL ok hf hz (by intro j; rw [hp]; revert j; decide)
  · exact goR ok hf hz (by intro j; rw [hp]; revert j; decide)

theorem Cal.up (h : Cal G p n x) (l : Live G p (n+6)) :
    Cal G p (n+6) (merge G p n x) := by
  intro t
  apply ((h (fun i => if i.2 then false else t i.1)).add (switch false)).imp
  rintro f hf ⟨e,w⟩ i a s
  exact (routed l h hf false w i a s (e _ _ _)).trans (e _ _ _)

theorem Focus.up {j : I × Bool} {Q : (V → C) → Prop} {P : (V → C) → A → Prop}
    (v : Focus G p n x j Q P) (h : Cal G p n x) (l : Live G p (n+6)) :
    Focus G p (n+6) (merge G p n x) j.1 Q P := by
  obtain ⟨i,b⟩ := j
  apply (Can.add v (switch b)).imp
  rintro f hf ⟨⟨u,e,q⟩,w⟩
  have H (k : I) (a : A) (s : Bool) :=
    routed l h hf b w k a s (e (k,!b) (by simp) a s)
  refine ⟨u,?_,?_⟩
  · intro k hk a s
    exact (H k a s).trans (e (k,b) (by simp [hk]) a s)
  · intro a
    simp only [H]
    exact q a
