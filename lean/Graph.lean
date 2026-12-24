import Init

namespace Stack
abbrev C := Fin 3
def other (x y : C) : C := ⟨(6 - x.val - y.val) % 3, by omega⟩
theorem third : ∀ x y z : C, x ≠ y → z ≠ x → z ≠ y → z = other x y := by decide
theorem diff : ∀ x y : C, x ≠ y → other x y ≠ x ∧ other x y ≠ y := by decide
theorem flip : ∀ x y : C, x ≠ y → other x (other x y) = y ∧ other (other x y) x = y := by decide
theorem commute : ∀ x y : C, other x y = other y x := by decide

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  diam : ∀ {u v}, u ≠ v → ¬adj u v → ∃ z, adj z u ∧ adj z v

def Shattered {V I : Type} (G : Graph V) (pin : I → V) : Prop :=
  ∀ a : I → C, ∃ f : V → C, (∀ u v, G.adj u v → f u ≠ f v) ∧ ∀ i, f (pin i) = a i

-- Stable singleton propagation domains. D.has v describes the surviving colours.
structure Domains (V : Type) where
  has : V → C → Prop
  live : ∀ v, ∃ x, has v x

noncomputable def Domains.col {V} (D : Domains V) (v : V) : Option C := by
  classical
  exact if h : ∃ x, ∀ y, D.has v y → y = x then some (Classical.choose h) else none

variable {V Ω I : Type}
theorem uniqueCol (D : Domains V) (v : V) (x : C) :
    D.col v = some x ↔ ∀ y, D.has v y → y = x := by
  classical
  unfold Domains.col
  split
  · rename_i h
    have k := Classical.choose_spec h
    obtain ⟨y,t⟩ := D.live v
    exact ⟨fun e _ hy => (k _ hy).trans (Option.some.inj e),
      fun e => congrArg some ((k _ t).symm.trans (e y t))⟩
  · rename_i h
    exact ⟨by intro t; contradiction,fun e => (h ⟨x,e⟩).elim⟩

def Link (D : Domains V) (u v : V) :=
  (∀ x, D.col u = some x → ¬ D.has v x) ∧ (∀ x, D.col v = some x → ¬ D.has u x)

def Stable (G : Graph V) (pin : I → V) (a : I → C) :=
  ∃ D : Domains V, (∀ u v, G.adj u v → Link D u v) ∧ ∀ i, D.col (pin i) = some (a i)

theorem stable_of_color (G : Graph V) (pin : I → V) (h : Shattered G pin) :
    ∀ a, Stable G pin a := by
  intro a
  obtain ⟨f,e,g⟩ := h a
  let D : Domains V := ⟨fun v x => x = f v,fun v => ⟨_,rfl⟩⟩
  refine ⟨D,?_,fun i => (uniqueCol D _ _).mpr (fun _ t => Eq.trans t (g i))⟩
  intro u v t
  exact ⟨fun x p q => e u v t (((uniqueCol D u x).mp p _ rfl).trans q),
    fun x p q => e u v t (((uniqueCol D v x).mp p _ rfl).trans q).symm⟩

structure Model (V Ω : Type) where
  dom : Ω → Domains V
  join : V → V → V
  edge : ∀ {x y}, (∃ w a, (dom w).col x = some a ∧ (dom w).col y = some a) →
    (∃ w, (dom w).col x ≠ (dom w).col y) →
    ∀ w, Link (dom w) (join x y) x ∧ Link (dom w) (join x y) y

noncomputable abbrev Model.col (M : Model V Ω) (w : Ω) := (M.dom w).col

theorem model_of_graph (G : Graph V) (pin : I → V) (h : ∀ a, Stable G pin a) :
    ∃ M : Model V (I → C), ∀ a i, M.col a (pin i) = some (a i) := by
  classical
  let f := fun a => Classical.choose (h a)
  have hf : ∀ a, (∀ u v, G.adj u v → Link (f a) u v) ∧ ∀ i, (f a).col (pin i) = some (a i) :=
    fun a => Classical.choose_spec (h a)
  let J := fun x y => if t : x ≠ y ∧ ¬G.adj x y then Classical.choose (G.diam t.1 t.2) else x
  refine ⟨⟨f,J,?_⟩, fun a => (hf a).2⟩
  rintro x y ⟨a,c,hx,hy⟩ ⟨b,hb⟩ w
  obtain ⟨z,hz⟩ := (f a).live y
  have zy := (uniqueCol (f a) y c).mp hy z hz
  subst z
  have t : x ≠ y ∧ ¬G.adj x y := ⟨fun e => hb (congrArg (f b).col e),
     fun e => (hf a).1 x y e |>.1 c hx hz⟩
  dsimp [J]
  rw [dif_pos t]
  have spec := Classical.choose_spec (G.diam t.1 t.2)
  exact ⟨(hf w).1 _ _ spec.1, (hf w).1 _ _ spec.2⟩

variable (M : Model V Ω)
theorem Model.force {x y : V} {w : Ω} {a b : C}
    (eq : ∃ e c, M.col e x = some c ∧ M.col e y = some c) (hx : M.col w x = some a)
    (hy : M.col w y = some b) (ne : a ≠ b) : M.col w (M.join x y) = some (other a b) := by
  have t := M.edge eq ⟨w,fun h => ne (Option.some.inj (hx.symm.trans (h.trans hy)))⟩ w
  exact (uniqueCol _ _ _).mpr (fun z hz => third _ _ _ ne
    (fun e => t.1.2 _ hx (e ▸ hz)) (fun e => t.2.2 _ hy (e ▸ hz)))

-- New data are indexed from the last read back towards the seed.
abbrev Word (n : Nat) := Fin n → Bool
def rest {α : Type} {n : Nat} (u : Fin (n+1) → α) : Fin n → α := fun i => u i.succ

def wire : {n : Nat} → (Fin (n+1) → V) → Word n → Bool → V → V
 | 0, d, _, e, seed => if e then M.join seed (d 0) else seed
 | _+1, d, u, e, seed =>
   let z := wire (rest d) (rest u) (u 0) seed
   if u 0 == e then z else M.join z (d 0)

def Free {n : Nat} (d : Fin (n+1) → V) (s : V) :=
  ∀ (v : Fin (n+1) → C) (x : C), ∃ w, (∀ i, M.col w (d i) = some (v i)) ∧ M.col w s = some x

theorem tailFree {n : Nat} {d : Fin (n+2) → V} {s} (h : Free M d s) :
    Free M (rest d) s := by
  intro v x
  obtain ⟨w,hw,hx⟩ := h (Fin.cases 0 v) x
  exact ⟨w, fun i => by simpa [rest] using hw i.succ,hx⟩

theorem uniform {n : Nat} {d : Fin (n+1) → V} {s} (h : Free M d s)
    (u : Word n) (e : Bool) {w} {a x : C} (hd : ∀ i, M.col w (d i) = some a)
    (hs : M.col w s = some x) (ne : x ≠ a) :
    M.col w (wire M d u e s) = some (if e then other x a else x) := by
  induction n generalizing e w with
  | zero =>
    cases e
    · exact hs
    obtain ⟨z,hz,hx⟩ := h (fun _ => x) x
    exact M.force ⟨z,x,hx,hz 0⟩ hs (hd 0) ne
  | succ n ih =>
    let y := if u 0 then other x a else x
    have inner := ih (tailFree M h) (rest u) (u 0) (fun i => hd i.succ) hs
    obtain ⟨z,hz,hx⟩ := h (Fin.cases y (fun _ => a)) x
    have iz := ih (w:=z) (tailFree M h) (rest u) (u 0)
      (fun i => by simpa [rest] using hz i.succ) hx
    have hz0 : M.col z (d 0) = some y := by simpa using hz 0
    have yn : y ≠ a := by unfold y; split; exact (diff x a ne).2; exact ne
    have out := M.force ⟨z,y,iz,hz0⟩ inner (hd 0) yn
    simp only [wire]
    cases h0 : u 0 <;> cases e <;> simp [h0, show other (other x a) a = x by rw [commute (other x a) a]; exact third a (other x a) x (Ne.symm (diff x a ne).2) ne (Ne.symm (diff x a ne).1) |>.symm] at inner out ⊢ <;> assumption

theorem joinOK {n : Nat} {d : Fin (n+2) → V} {s} (h : Free M d s)
    (u : Word (n+1)) : ∃ z c, M.col z (wire M (rest d) (rest u) (u 0) s) = some c ∧ M.col z (d 0) = some c := by
  let y : C := if u 0 then other 1 0 else 1
  obtain ⟨z,hz,hx⟩ := h (Fin.cases y (fun _ => 0)) 1
  refine ⟨z,y,?_,by simpa using hz 0⟩
  rw [uniform M (tailFree M h) (rest u) (u 0) (a:=0)
        (fun i => by simpa [rest] using hz i.succ) hx (by decide)]

def paint (a b c : C) (j i : Nat) : C := if i < j then b else if i = j then c else a
def prev {n : Nat} (u : Word n) (e : Bool) (j : Fin n) : Bool :=
  if h : 0 < j.val then u ⟨j.val-1, by omega⟩ else e

theorem pivot {n : Nat} {d : Fin (n+1) → V} {s} (h : Free M d s)
    (u : Word n) (e : Bool) (j : Fin n) {w} {a b c : C}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hd : ∀ i, M.col w (d i) = some (paint a b c j.val i.val))
    (hs : M.col w s = some (if prev u e j then b else c)) :
    M.col w (wire M d u e s) = some (if u j == e then c else a) := by
  have ca := (third c a b ac.symm bc ab.symm).symm
  have ba := (third b a c ab.symm bc.symm ac.symm).symm
  have cb := (third c b a bc.symm ac ab).symm
  have bc' := (third b c a bc ab ac).symm
  have ab' := (third a b c ab ac.symm bc.symm).symm
  induction n generalizing e with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have ok := joinOK M h u
    cases j using Fin.cases with
    | zero =>
      have hh : ∀ i, M.col w (rest d i) = some a := fun i => by simpa [paint,rest] using hd i.succ
      have h0 : M.col w (d 0) = some c := by simpa [paint] using hd 0
      simp [prev] at hs
      have ne : (if e then b else c) ≠ a := by cases e <;> simp [ab.symm, ac.symm]
      have hw := uniform M (tailFree M h) (rest u) (u 0) hh hs ne
      simp only [wire]
      cases e <;> cases he : u 0 <;> simp [he, ca, ba] at hw ok ⊢
      · exact hw
      · rw [M.force ok hw h0 bc,bc']
      · rw [M.force ok hw h0 bc,bc']
      · exact hw
    | succ j =>
      have hh : ∀ i, M.col w (rest d i) = some (paint a b c j.val i.val) := fun i => by
        simpa [paint,rest] using hd i.succ
      have h0 : M.col w (d 0) = some b := by simpa [paint] using hd 0
      have pr : prev u e j.succ = prev (rest u) (u 0) j := by
        rcases j with ⟨_|j,hj⟩ <;> simp [prev,rest]
      rw [pr] at hs
      have hw := ih (tailFree M h) (rest u) (u 0) j hh hs
      simp only [wire]
      simp only [rest] at hw
      cases e <;> cases he : u 0 <;> cases hj : u j.succ <;> simp [he,hj] at hw ok ⊢ <;>
        first | exact hw | rw [M.force ok hw h0 bc.symm,cb] | rw [M.force ok hw h0 ab,ab']

theorem split {n : Nat} {u v : Word n} (ne : u ≠ v) :
    ∃ j, u j ≠ v j ∧ ∀ i, i < j → u i = v i := by
  induction n with
  | zero => exact (ne (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    by_cases h : u 0 = v 0
    · have nr : rest u ≠ rest v := by
        intro eq
        apply ne
        funext i
        cases i using Fin.cases
        · exact h
        · exact congrFun eq _
      obtain ⟨j,hj,he⟩ := ih nr
      refine ⟨j.succ,hj,?_⟩
      intro i hi
      cases i using Fin.cases
      · exact h
      · exact he _ (Fin.succ_lt_succ_iff.mp hi)
    · exact ⟨0,h,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem prev_eq {n : Nat} {u v : Word n} {j : Fin n} (h : ∀ i, i < j → u i = v i) :
    prev u false j = prev v false j := by
  unfold prev
  split
  · exact h _ (by change j.val - 1 < j.val; omega)
  · rfl

end Stack
