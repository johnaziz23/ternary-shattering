import Record
namespace Stack
variable {V Ω : Type} {m r : Nat} {l : Nat → Nat} {M : Model V Ω} (N : Net M m r l)
abbrev Board (m r : Nat) := Fin r → Word m
abbrev Schedule (l : Nat → Nat) (r : Nat) := (i : Fin r) → Word (l i.val)
def hist (U : Board m r) : Hist m := fun i => if h : i < r then U ⟨i,h⟩ else fun _ => false
def sched (p : Schedule l r) : Sched l := fun i => if h : i < r then p ⟨i,h⟩ else fun _ => false
def endpt (p : Schedule l r) (U : Board m r) := Y N (hist U) (sched p) r

def failure (U : Board m r) (p : Schedule l r) (s : Nat) (j : Fin m) (c : Record s) :=
  ∃ W : Board m r, Hit N (hist U) (hist W) (sched p) s j ∧ sig (hist W) j s = c

theorem greatest {r : Nat} (P : Nat → Prop) (h : ∃ i, i < r ∧ P i) :
    ∃ i, i < r ∧ P i ∧ ∀ k, i < k → k < r → ¬P k := by
  classical
  induction r with
  | zero => obtain ⟨_,e,_⟩ := h; omega
  | succ r ih =>
    by_cases e : P r
    · exact ⟨r,by omega,e,by intros; omega⟩
    have H : ∃ i, i < r ∧ P i := by
      obtain ⟨i,t,a⟩ := h
      exact ⟨i,by by_cases z : i = r; exact (e (z ▸ a)).elim; omega,a⟩
    obtain ⟨i,hi,hp,G⟩ := ih H
    refine ⟨i,by omega,hp,?_⟩
    intro k hk hr
    by_cases z : k = r
    · exact z.symm ▸ e
    · exact G k hk (by omega)

theorem findSplit {U W : Board m r} {p : Schedule l r} (ne : U ≠ W)
    (e : endpt N p U = endpt N p W) :
    ∃ s : Fin (r-1), ∃ j c, failure N U p s.val j c := by
  classical
  have D : ∃ i, i < r ∧ hist U i ≠ hist W i := by
    apply Classical.byContradiction
    intro a
    apply ne
    funext i
    have h : hist U i.val = hist W i.val := Classical.byContradiction (fun z => a ⟨_,i.isLt,z⟩)
    simpa [hist,i.isLt] using h
  obtain ⟨s,hr,t,G⟩ := greatest _ D
  obtain ⟨j,a,b⟩ := split t
  have H : Hit N (hist U) (hist W) (sched p) s j :=
    ⟨e,a,b,fun i lo hi => Classical.byContradiction (G i lo hi)⟩
  have lt : s < r-1 := by
    apply Classical.byContradiction
    intro z
    exact compressed N hr H H (fun _ _ => rfl) (fun _ _ _ => by omega) rfl
  exact ⟨⟨s,lt⟩,j,_,W,H,rfl⟩

def shift (s : Nat) (p : Schedule l r) (a : Word (l (s+1))) : Schedule l r :=
  fun i j => if s < i.val then
     if h : j.val < l (s+1) then Bool.xor (p i j) (a ⟨j.val,h⟩) else p i j
     else p i j

theorem undo (s : Nat) (p : Schedule l r) (a : Word (l (s+1))) :
    shift s (shift s p a) a = p := by
  funext i j
  simp only [shift]
  split
  · split
    · exact (show ∀ x y : Bool, Bool.xor (Bool.xor x y) y = x by decide) _ _
    · rfl
  · rfl

theorem orbit (mono : ∀ i k, i ≤ k → k < r → l i ≤ l k)
    (U : Board m r) (s : Fin (r-1)) (j : Fin m) (c : Record s.val)
    {p q : Schedule l r} {a b : Word (l (s.val+1))}
    (hp : failure N U p s.val j c) (hq : failure N U q s.val j c)
    (e : shift s.val p a = shift s.val q b) : p = q ∧ a = b := by
  obtain ⟨W,H,E⟩ := hp
  obtain ⟨T,K,F⟩ := hq
  have pre : ∀ i, i ≤ s.val → sched p i = sched q i := by
    intro i hi
    have ir : i < r := by omega
    have he := congrFun e ⟨i,ir⟩
    funext k; simpa [sched,ir,shift,Nat.not_lt.mpr hi] using congrFun he k
  by_cases ab : a = b
  · subst b
    exact ⟨by rw [← undo s.val p a,e,undo],rfl⟩
  exfalso
  apply compressed N (by omega) H K pre _ (E.trans F.symm)
  intro i hi ir e'
  have pq : p ⟨i,ir⟩ = q ⟨i,ir⟩ := by simpa [sched,ir] using e'
  apply ab
  funext k
  have he := congrFun (congrFun e ⟨i,ir⟩) ⟨k.val,Nat.lt_of_lt_of_le k.isLt (mono _ _ hi ir)⟩
  simp only [shift,hi,if_true,k.isLt,dif_pos,pq] at he
  exact (show ∀ x y z : Bool, Bool.xor x y = Bool.xor x z → y = z by decide) _ _ _ he
end Stack
