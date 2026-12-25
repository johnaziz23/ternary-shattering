import Tree
namespace MC
abbrev Idx := ((Unit × Bool) × Bool) × Bool
def pos (j : Idx) : Nat := j.2.toNat + 2*j.1.2.toNat + 4*j.1.1.2.toNat
def atPos (k : Nat) : Idx := ((((),decide (k ≥ 4)),decide (k % 4 ≥ 2)), decide (k % 2 = 1))
theorem index (j : Idx) : atPos (pos j) = j ∧ pos j < 8 := by
  obtain ⟨⟨⟨⟨⟩,a⟩,b⟩,c⟩ := j
  cases a <;> cases b <;> cases c <;> decide

variable {V A : Type} {G : Graph V} {p : Nat → V} {n : Nat}
def ctl (g u v r : C) (i : Fin 4) : C :=
  match i.val with | 0 => g | 1 => u | 2 => v | _ => r

def gp (p : Nat → V) (n : Nat) (j : Idx) (s : Bool) (i : Fin 4) :=
  p (n + (match i.val with
    | 0 => pos j + 8*s.toNat
    | 1 => 24
    | 2 => 25
    | _ => pos j + 16))

theorem program {P : (V → C) → Prop} (h : Can G p n P)
    (g : Idx → Bool → C) (u v : C) (r : Idx → C) :
    Can G p (n+26) (fun f => P f ∧ ∀ j s i, f (gp p n j s i) = ctl (g j s) u v (r j) i) := by
  let a := fun i : Fin 26 =>
    if i.val < 8 then g (atPos i.val) false
    else if i.val < 16 then g (atPos (i.val-8)) true
    else if i.val < 24 then r (atPos (i.val-16))
    else if i.val = 24 then u else v
  apply (h.add a).imp
  rintro f _ ⟨w,t⟩
  refine ⟨w,?_⟩
  intro j s i
  obtain ⟨e,b⟩ := index j
  have t0 (k : Nat) (hk : k < 26) : f (p (n+k)) = a ⟨k,hk⟩ := t ⟨k,hk⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · cases s
    · change f (p (n+pos j)) = _
      rw [t0 _ (by omega)]
      simp [a,b,e,ctl]
    · change f (p (n+(pos j+8))) = _
      rw [t0 _ (by omega)]
      simp [a,show ¬pos j+8 < 8 by omega,show pos j+8 < 16 by omega,e,ctl]
  · exact t ⟨24,by decide⟩
  · exact t ⟨25,by decide⟩
  · change f (p (n+(pos j+16))) = _
    rw [t0 _ (by omega)]
    simp [a,show ¬pos j+16 < 8 by omega,show ¬pos j+16 < 16 by omega,show pos j+16 < 24 by omega,e,ctl]

abbrev Data (V A : Type) := Idx → A → V
noncomputable def split (G : Graph V) (p : Nat → V) (n : Nat) (x : Data V A) : Row V Idx A :=
  fun i a s => H4 G (x i a) (gp p n i s)

variable {x : Data V A}
def Ready (G : Graph V) (p : Nat → V) (n : Nat) (x : Data V A) :=
  Can G p n (fun f => ∀ i a, f (x i a) = 2)

theorem guardOK (l : Live G p (n+26)) (h : Ready G p n x)
    (j : Idx) (a : A) (s : Bool) : HOK G (x j a) (gp p n j s) := by
  apply HLegal
  intro c
  obtain ⟨f,hf,w,t⟩ := (program h (fun _ _ => c 0) (c 1) (c 2) (fun _ => c 3)).realize l
  refine ⟨f,hf,w j a,?_⟩
  intro i
  rw [t]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl <;> rfl

theorem splitCal (l : Live G p (n+26)) (h : Ready G p n x) :
    Cal G p (n+26) (split G p n x) := by
  intro b
  apply (program h (fun j _ => B (b j)) 2 2 (fun j => B (b j))).imp
  rintro f hf ⟨w,t⟩ i a s
  have ok := guardOK l h i a s
  cases e : b i
  · exact cal0 ok hf (w i a) (by intro k; rw [t,e]; rfl)
  · exact cal1 ok hf (w i a) (by intro k; rw [t,e]; rfl)

theorem splitRead (l : Live G p (n+26)) (h : Ready G p n x)
    (j : Idx) {P : (V → C) → Prop} (z : Can G p n P) :
    Focus G p (n+26) (split G p n x) j P (fun f a => f (x j a) = 0) := by
  apply (program z (fun i s => if i=j then rail s else 0) 0 0 (fun _ => 0)).imp
  rintro f hf ⟨w,t⟩
  refine ⟨w,?_,?_⟩
  · intro i ne a s
    exact idle (guardOK l h i a s) hf (by intro k; rw [t,if_neg ne]; rfl)
  intro a
  have L := leftRail (guardOK l h j a false) hf (by intro k; rw [t,if_pos rfl]; rfl)
  have R := rightRail (guardOK l h j a true) hf (by intro k; rw [t,if_pos rfl]; rfl)
  constructor
  · intro q
    have d := L.2 (q false)
    have e := R.2 (q true)
    exact (show ∀ c : C, c ≠ 2 → c ≠ 1 → c = 0 by decide) _ d e
  · intro e s
    cases s
    · exact L.1 e
    · exact R.1 e

noncomputable def build (G : Graph V) (p : Nat → V) (n : Nat) (x : Data V A) :=
  merge G p (n+38) (merge G p (n+32) (merge G p (n+26) (split G p n x))) ()

theorem layerCal (l : Live G p (n+44)) (h : Ready G p n x) :
    Can G p (n+44) (fun f => ∀ a s, f (build G p n x a s) = 2) := by
  have u := (((splitCal (l.down (by omega)) h).up
    (l.down (by omega))).up (l.down (by omega))).up l
  obtain ⟨c,w⟩ := u (fun _ => false)
  let flip : C → C := fun t => ⟨2-t.val, by omega⟩
  have inv : ∀ t, flip (flip t) = t := by unfold flip; decide
  refine ⟨fun i => flip (c i),?_⟩
  intro f hf e a s
  have ff : Proper G (fun v => flip (f v)) := by
    intro b d g eq
    exact hf b d g ((inv _).symm.trans ((congrArg flip eq).trans (inv _)))
  have m := w _ ff (fun i hi => by simp only [e i hi, inv]) () a s
  exact (inv _).symm.trans (congrArg flip m)

theorem layerRead (l : Live G p (n+44)) (h : Ready G p n x)
    (j : Idx) {P : (V → C) → Prop} (z : Can G p n P) :
    Can G p (n+44) (fun f => P f ∧ ∀ a, (∀ s, f (build G p n x a s) = 0) ↔ f (x j a) = 0) := by
  have u := splitCal (l.down (by omega)) h
  have v := u.up (l.down (by omega))
  have y := v.up (l.down (by omega))
  have m := (((splitRead (l.down (by omega)) h j z).up u
    (l.down (by omega))).up v (l.down (by omega))).up y l
  exact Can.imp m (fun _ _ q => ⟨q.1,q.2.2⟩)
