import Count
namespace Stack
def K (m : Nat) (l : Nat → Nat) : Nat → Nat
 | 0 => m+2
 | i+1 => K m l i + 5 + l i

def atLayer {A : Type} (m : Nat) (l : Nat → Nat) (i : Nat) (f : Nat → A) :
    Local (l i) A :=
  let k := K m l i
  ⟨f k,f (k+1),f (k+2),f (k+3),fun j => f (k+4+j.val)⟩
def value {l} (a : Local l C) (i : Nat) : C :=
  match i with
  | 0 => a.seed
  | 1 => a.one
  | 2 => a.two
  | 3 => a.ctrl
  | j+4 => if h : j < l+1 then a.bits ⟨j,h⟩ else 0

variable {m r k n : Nat} {l : Nat → Nat} {V : Type}
theorem monoK (m : Nat) (l : Nat → Nat) {i j} (e : i ≤ j) : K m l i ≤ K m l j := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [K]; omega

def assign (d : Setting m) (x : C) (b : Plan l) : Nat → Nat → C
 | 0 => fun j => if h : j < m+1 then d ⟨j,h⟩ else x
 | i+1 => fun j => if j < K m l i then assign d x b i j else value (b i) (j-K m l i)

theorem earlier (d : Setting m) (x : C) (b : Plan l) {i j}
    (lo : i ≤ r) (hi : j < K m l i) : assign d x b r j = assign d x b i j := by
  induction lo with
  | refl => rfl
  | @step a e ih =>
    simp only [assign,if_pos (Nat.lt_of_lt_of_le hi (monoK m l e)),ih]

theorem write (d : Setting m) (x : C) (b : Plan l) {i} (hi : i < r) (j : Nat)
    (hj : j < 5+l i) : assign d x b r (K m l i+j) = some (value (b i) j) := by
  rw [earlier d x b (i:=i+1) hi (by rw [K]; omega)]; simp [assign]; omega

theorem build {M : Model V (Fin k → C)} (pin : Fin k → V)
    (ok : ∀ a i, M.col a (pin i) = some (a i)) (fit : K m l r ≤ k) : Nonempty (Net M m r l) := by
  have init : m+2 ≤ k := Nat.le_trans (monoK m l (Nat.zero_le r)) fit
  let f : Nat → V := fun j => pin ⟨if j < k then j else 0,by split <;> omega⟩
  refine ⟨⟨fun i => f i.val,f (m+1),fun i => atLayer m l i f,?_⟩⟩
  intro d x b
  let a : Fin k → C := fun i => assign d x b r i.val
  have col : ∀ j, j < k → M.col a (f j) = some (assign d x b r j) := by
    intro j hj
    unfold f
    rw [ok]
    simp [a,hj]
  refine ⟨a,?_,?_,?_⟩
  · funext j
    rw [Function.comp_apply,col _ (by omega),earlier d x b (i:=0) (by omega) (by rw [K];omega)]
    simp [assign,j.isLt]
  · rw [col _ (by omega),earlier d x b (i:=0) (by omega) (by rw [K];omega)]
    simp [assign]
  · intro i hi
    have layer : ∀ j, j < 5+l i → M.col a (f (K m l i+j)) = some (value (b i) j) := by
      intro j hj
      have e := Nat.le_trans (monoK m l (i:=i+1) hi) fit
      rw [K] at e
      rw [col _ (by omega),write d x b hi j hj]
    have z : ∀ j : Fin (l i+1), M.col a (f (K m l i+4+j.val)) = some ((b i).bits j) := by
      intro j
      rw [show K m l i+4+j.val = K m l i+(j.val+4) by omega,layer _ (by omega)]
      simp [value,j.isLt]
    unfold atLayer Local.map
    dsimp
    have l0 := layer 0 (by omega); simp only [Nat.add_zero] at l0; rw [l0,layer 1 (by omega),layer 2 (by omega),layer 3 (by omega)]; simp only [Function.comp_def]; rw [funext z]; rfl

theorem stable_bound (G : Graph V) (verts : Deck V n) (pin : Fin k → V)
    (sh : ∀ a, Stable G pin a) (pos : 0 < m) (cost : Budget m r l) (fit : K m l r ≤ k) :
    2^(m*r) ≤ n*2 := by
  obtain ⟨M,H⟩ := model_of_graph G pin sh
  obtain ⟨N⟩ := build pin H fit
  exact count N verts cost pos

theorem finite (G : Graph V) (verts : Deck V n) (pin : Fin k → V)
    (sh : Shattered G pin) (pos : 0 < m) (cost : Budget m r l) (fit : K m l r ≤ k) :
    2^(m*r) ≤ n*2 :=
  stable_bound G verts pin (stable_of_color G pin sh) pos cost fit

theorem forbidden (G : Graph V) (verts : Deck V n) (pin : Fin k → V)
    (pos : 0 < m) (cost : Budget m r l) (fit : K m l r ≤ k)
    (small : n*2 < 2^(m*r)) : ∃ a, ¬ Stable G pin a := by
  apply Classical.byContradiction
  intro h
  exact Nat.not_le_of_lt small (stable_bound G verts pin
    (fun a => Classical.byContradiction (fun hn => h ⟨a,hn⟩)) pos cost fit)

#print axioms forbidden
#print axioms finite
end Stack
