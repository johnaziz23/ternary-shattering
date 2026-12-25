import Deck
import Layer
namespace MC
open Stack (Deck)
variable {V A R : Type} {G : Graph V} {p : Nat → V} {n : Nat}

def Distinguish (G : Graph V) (p : Nat → V) (n : Nat) (e : A → R → V) :=
  ∀ a b, a ≠ b → Can G p n (fun f =>
    ¬ ((∀ r, f (e a r) = 0) ↔ (∀ r, f (e b r) = 0)))

structure Store (G : Graph V) (p : Nat → V) (n : Nat) (A R : Type) where
  code : A → R → V
  init : Can G p n (fun f => ∀ a r, f (code a r) = 2)
  sep : Distinguish G p n code

def seed (G : Graph V) (p : Nat → V) : Store G p 2 Bool Unit where
  code b _ := p b.toNat
  init := by
    refine ⟨fun _ => 2, fun f _ w a _ => w _ ?_⟩
    cases a <;> decide
  sep := by
    intro a b ne
    refine ⟨fun i => if i = 0 then 0 else 1, ?_⟩
    intro f _ w
    have h0 : f (p 0) = 0 := w 0 (by decide)
    have h1 : f (p 1) = 1 := w 1 (by decide)
    cases a <;> cases b <;> simp_all

noncomputable def Store.next (s : Store G p n A R) (l : Live G p (n+44)) :
    Store G p (n+44) (Idx → A) (R × Bool) := by
  let x : Data V ((Idx → A) × R) := fun i z => s.code (z.1 i) z.2
  have h : Ready G p n x := s.init.imp (fun _ _ w i z => w (z.1 i) z.2)
  refine ⟨fun a r => build G p n x (a,r.1) r.2, ?_, ?_⟩
  · exact (layerCal l h).imp (fun _ _ w a r => w (a,r.1) r.2)
  intro a b ne
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := Classical.byContradiction (fun u =>
    ne (funext (fun j => Classical.byContradiction (fun d => u ⟨j,d⟩))))
  apply (layerRead l h j (s.sep _ _ hj)).imp
  rintro f _ ⟨w,t⟩
  have transfer (u : Idx → A) :
      (∀ r : R × Bool, f (build G p n x (u,r.1) r.2) = 0) ↔
      ∀ r, f (s.code (u j) r) = 0 :=
    ⟨fun q r => (t (u,r)).mp (fun v => q (r,v)),fun q r => (t (u,r.1)).mpr (q r.1) r.2⟩
  exact fun eq => w ((transfer a).symm.trans (eq.trans (transfer b)))

def expansion {t : Nat} (d : Deck A t) : Deck (Idx → A) (t^8) :=
  (d.pow 8).bij (fun f j => f ⟨pos j,(index j).2⟩) (fun f i => f (atPos i.val))
    (by
      intro f
      funext i
      have z : ∀ k : Fin 8, pos (atPos k.val) = k.val := by decide
      exact congrArg f (Fin.ext (z i)))
    (by intro f; funext j; exact congrArg f (index j).1)

def double {t : Nat} (d : Deck (R → V) t) : Deck (R × Bool → V) (t*t) :=
  (d.prod d).bij (fun q r => if r.2 then q.2 r.1 else q.1 r.1)
    (fun f => (fun r => f (r,false),fun r => f (r,true))) (by intro q; rfl)
    (by intro f; funext ⟨r,b⟩; cases b <;> rfl)

theorem bank {N : Nat} (dV : Deck V N) (d : Nat) (l : Live G p (2+44*d)) :
    ∃ (A R : Type), Nonempty (Store G p (2+44*d) A R) ∧
      Nonempty (Deck A (2^(8^d))) ∧ Nonempty (Deck (R → V) (N^(2^d))) := by
  induction d with
  | zero =>
    refine ⟨Bool,Unit,⟨seed G p⟩,⟨by simpa using Stack.boolDeck⟩,?_⟩
    simp only [Nat.pow_zero,Nat.pow_one]
    exact ⟨dV.bij (fun v _ => v) (fun f => f ()) (fun _ => rfl) (fun _ => rfl)⟩
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at l ⊢
    obtain ⟨A,R,⟨s⟩,⟨words⟩,⟨labels⟩⟩ := ih (l.down (by omega))
    refine ⟨Idx → A,R × Bool,⟨s.next l⟩,⟨?_⟩,⟨?_⟩⟩
    · rw [Nat.pow_succ 8,Nat.pow_mul]
      exact expansion words
    · rw [Nat.pow_succ 2 d,Nat.mul_two,Nat.pow_add]
      exact double labels

theorem count {N : Nat} (dV : Deck V N) (d : Nat) (l : Live G p (2+44*d)) :
    2^(8^d) ≤ N^(2^d) := by
  obtain ⟨A,R,⟨s⟩,⟨words⟩,⟨labels⟩⟩ := bank dV d l
  rw [← words.size]
  apply Stack.bound words.uniq labels s.code
  intro a _ b _ eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨f,_,w⟩ := (s.sep a b ne).realize l
  exact w (by rw [eq])
