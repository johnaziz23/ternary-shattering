import Init
namespace Stack
variable {A B : Type} {n m : Nat}
structure Deck (A : Type) (n : Nat) where
  xs : List A
  size : xs.length = n
  uniq : xs.Nodup
  full : ∀ x, x ∈ xs

def cross (a : List A) (b : List B) := a.flatMap (fun x => b.map (Prod.mk x))
@[simp] theorem member {a : List A} {b : List B} {x y} :
    (x,y) ∈ cross a b ↔ x ∈ a ∧ y ∈ b := by simp [cross]

@[simp] theorem sizeCross (a : List A) (b : List B) :
    (cross a b).length = a.length*b.length := by
  induction a with
  | nil => simp [cross]
  | cons a l ih => simp [cross,Nat.succ_mul] at ih ⊢; omega

theorem mapND {a : List A} (nd : a.Nodup) {f : A → B}
    (inj : ∀ x ∈ a, ∀ y ∈ a, f x = f y → x = y) : (a.map f).Nodup := by
  induction a with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      exact nd.1 ((inj y (by simp [hy]) x (by simp) e) ▸ hy)
    · exact ih nd.2 (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))

theorem crossND {a : List A} {b : List B} (h : a.Nodup) (k : b.Nodup) :
    (cross a b).Nodup := by
  induction a with
  | nil => simp [cross]
  | cons x l ih =>
    rw [List.nodup_cons] at h
    change (b.map (Prod.mk x) ++ cross l b).Nodup
    refine List.nodup_append.mpr ⟨mapND k (by simp),ih h.2,?_⟩
    intro u hu v hv eq
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
    subst v
    exact h.1 (member.mp hv).1

def Deck.prod (a : Deck A n) (b : Deck B m) : Deck (A × B) (n*m) :=
  ⟨cross a.xs b.xs,by simp [a.size,b.size],crossND a.uniq b.uniq,
    fun ⟨x,y⟩ => member.mpr ⟨a.full x,b.full y⟩⟩

def Deck.bij (a : Deck A n) (f : A → B) (g : B → A)
    (l : ∀ x, g (f x) = x) (r : ∀ y, f (g y) = y) : Deck B n :=
  ⟨a.xs.map f,by simp [a.size],mapND a.uniq (fun x _ y _ e =>
     (l x).symm.trans ((congrArg g e).trans (l y))),fun y => List.mem_map.mpr ⟨_,a.full _,r y⟩⟩

def finDeck (n : Nat) : Deck (Fin n) n := by
  refine ⟨List.finRange n,by simp,?_,List.mem_finRange⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    exact ⟨by simp; intro x e; exact Nat.succ_ne_zero _ (congrArg Fin.val e),mapND ih (by simp)⟩

def boolDeck : Deck Bool 2 := ⟨[true,false],rfl,by decide,by decide⟩
def emptyPi (D : Fin 0 → Type) : Deck ((i : Fin 0) → D i) 1 :=
  ⟨[fun i => Fin.elim0 i],rfl,by simp,fun f => by simp; funext i; exact Fin.elim0 i⟩
def piNext {D : Fin (n+1) → Type} {x y}
    (a : Deck (D 0) x) (b : Deck ((i : Fin n) → D i.succ) y) :
    Deck ((i : Fin (n+1)) → D i) (x*y) :=
  (a.prod b).bij (fun z i => Fin.cases z.1 z.2 i) (fun f => (f 0, fun i => f i.succ))
    (fun z => by simp) (fun f => by funext i; cases i using Fin.cases <;> simp)
def Deck.pow (a : Deck A n) (k : Nat) : Deck (Fin k → A) (n^k) := by
  induction k with
  | zero => exact emptyPi _
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    exact piNext (D:=fun _ => A) a ih

theorem smaller {a b : List A} (h : a.Nodup) (t : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  classical
  induction a generalizing b with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at h
    have H := ih (b:=b.erase x) h.2 (fun y hy =>
      (List.mem_erase_of_ne (show y ≠ x from fun e => h.1 (e ▸ hy))).mpr
        (t y (by simp [hy])))
    have hx := t x (by simp)
    have pos : 0 < b.length := by cases b <;> simp_all
    rw [List.length_erase,if_pos hx] at H
    simp; omega

theorem bound {a : List A} (h : a.Nodup) (d : Deck B n) (f : A → B)
    (inj : ∀ x ∈ a, ∀ y ∈ a, f x = f y → x = y) : a.length ≤ n := by
  simpa [d.size] using (smaller (mapND h inj) (fun x _ => d.full x))

open Classical in
noncomputable def tally (a : List A) (P : A → Prop) :=
  (a.filter (fun x => decide (P x))).length
theorem union (a : List A) (b : List B) (P : A → Prop) (Q : B → A → Prop)
    (h : ∀ x, P x → ∃ y ∈ b, Q y x) (k t : Nat)
    (cap : ∀ y ∈ b, tally a (Q y)*k ≤ t) : tally a P*k ≤ b.length*t := by
  classical
  induction b generalizing P with
  | nil =>
    have e : tally a P = 0 := by
      unfold tally; rw [← List.countP_eq_length_filter,List.countP_eq_zero]
      intro x _
      simp; intro hx
      simpa using h x hx
    simp [e]
  | cons y b ih =>
    have H := ih (fun x => P x ∧ ¬Q y x) (by
      intro x e; obtain ⟨z,hz,f⟩ := h x e.1
      rcases List.mem_cons.mp hz with rfl|hb
      · exact (e.2 f).elim
      exact ⟨z,hb,f⟩) (fun z hz => cap z (by simp [hz]))
    have sub : ∀ l : List A, tally l P ≤ tally l (Q y) + tally l (fun x => P x ∧ ¬Q y x) := by
      intro l; induction l with
      | nil => simp [tally]
      | cons x l hl =>
        unfold tally at *
        by_cases e : P x <;> by_cases f : Q y x <;> simp [e,f] at hl ⊢ <;> omega
    have u := Nat.mul_le_mul_right k (sub a)
    rw [Nat.add_mul] at u
    rw [List.length_cons,Nat.succ_mul]
    have g := cap y (by simp)
    omega
end Stack
