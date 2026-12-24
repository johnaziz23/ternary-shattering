import Collision
import Certificate
namespace Stack
open Shattering
def encode (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r+1 => 2^r * (f 0).toNat + encode (fun i => f (i+1)) r
theorem small (f : Nat → Bool) (r : Nat) : encode f r < 2^r := by
  induction r generalizing f with
  | zero => simp [encode]
  | succ r ih =>
    have t := ih (fun i => f (i+1))
    rw [encode,Nat.pow_succ]
    cases f 0 <;> simp <;> omega

theorem read (f : Nat → Bool) (r : Nat) : encode f (r+1) / 2^r % 2 = (f 0).toNat := by
  rw [encode,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt (small _ _)]
  cases f 0 <;> rfl

theorem lower (f : Nat → Bool) {k r : Nat} (e : k < r) :
    encode f (r+1) / 2^k % 2 = encode (fun i => f (i+1)) r / 2^k % 2 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← Nat.pow_succ]
  have h := Nat.pow_dvd_pow 2 e
  rw [← Nat.mod_mod_of_dvd (encode f (r+1)) h,encode,Nat.add_comm,
    Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ h]

theorem putInRow (f : Nat → Bool) : ∃ i : Fin rows.length, encode f 9 ∈ rows[i.val] := by
  have h : encode f 9 ∈ rows.flatten :=
    partition.mem_iff.mpr (List.mem_range.mpr (small f 9))
  obtain ⟨g,hg,he⟩ := List.mem_flatten.mp h
  obtain ⟨i,t,rfl⟩ := List.getElem_of_mem hg
  exact ⟨⟨i,t⟩,he⟩

noncomputable def group (f : Nat → Bool) := Classical.choose (putInRow f)
theorem valid {f g : Nat → Bool} (h : group f = group g) :
    ∃ w, run (encode f 9) (encode g 9) 9 2 2 w = true := by
  have aux : ∀ {gs}, Every Good gs → ∀ a ∈ gs, Good a := by
    intro gs H
    induction H with
    | nil => simp
    | cons ha _ ih =>
      intro a e
      rcases List.mem_cons.mp e with rfl|e
      · exact ha
      · exact ih a e
  have hf : encode f 9 ∈ rows[(group f).val] := Classical.choose_spec (putInRow f)
  have hg : encode g 9 ∈ rows[(group g).val] := Classical.choose_spec (putInRow g)
  replace hf : encode f 9 ∈ rows[(group g).val] := (congrArg (fun z : Fin rows.length => encode f 9 ∈ rows[z.val]) h).mp hf
  exact aux allRows _ (List.getElem_mem (l:=rows) (group g).isLt) (encode f 9,encode g 9)
    (List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨_,hg,rfl⟩⟩)

def num (x : C) := x.val + 1
theorem numOther : ∀ x y : C, x ≠ y → num (other x y) = 6-num x-num y := by decide
theorem numMark : ∀ b, num (mark b) = 1+2*b.toNat := by decide
theorem decode {a : Nat} (lo : a ≠ 0) (hi : a < 4) : ∃ x : C, num x = a :=
  ⟨⟨a-1,by omega⟩,by simp [num];omega⟩
theorem numInj {x y : C} (e : num x = num y) : x = y := Fin.ext (Nat.add_right_cancel e)

variable {m : Nat} {U W : Hist m} {j : Fin m}
def chunk (U : Hist m) (j : Fin m) (i : Nat) := fun k => U (i+k) j

theorem play {n i a b w : Nat} {x y : C} (tr : Trace U W j i x y)
    (hp : ∀ t, t < i+n → prev (U t) false j = prev (W t) false j)
    (A : ∀ k, k < n → a / 2^k % 2 = encode (chunk U j i) n / 2^k % 2)
    (B : ∀ k, k < n → b / 2^k % 2 = encode (chunk W j i) n / 2^k % 2)
    (R : run a b n (num x) (num y) w = true) : Trace U W j (i+n) 1 1 := by
  induction n generalizing i x y w with
  | zero =>
    simp [run] at R
    simpa only [numInj (x:=x) (y:=1) R.1,numInj (x:=y) (y:=1) R.2] using tr
  | succ n ih =>
    have d := A n (by omega)
    have e := B n (by omega)
    rw [read] at d e
    simp only [chunk,Nat.add_zero] at d e
    rw [run] at R
    simp only [d,e,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at R
    let z := if (U i j).toNat = (W i j).toNat then w%4 else 1+2*(W i j).toNat
    obtain ⟨⟨⟨⟨ha,hopt⟩,hna⟩,hnb⟩,rest⟩ := R
    obtain ⟨u,hu⟩ := decode ha (Nat.mod_lt w (by decide))
    have hz : z ≠ 0 ∧ z < 4 := by
      unfold z; split
      · exact ⟨ha,Nat.mod_lt w (by decide)⟩
      · cases W i j <;> decide
    obtain ⟨v,hv⟩ := decode hz.1 hz.2
    have opt : (U i j = W i j ∧ u = v) ∨ (u = mark (U i j) ∧ v = mark (W i j)) := by
      by_cases E : U i j = W i j
      · exact .inl ⟨E,numInj (hu.trans (by rw [hv]; simp [z,E]))⟩
      · have D : (U i j).toNat ≠ (W i j).toNat := by
          revert E; cases U i j <;> cases W i j <;> decide
        right
        exact ⟨numInj (hu.trans ((hopt.resolve_left D).trans (numMark _).symm)),
          numInj (hv.trans (by simp [z,D,numMark]))⟩
    have nu : x ≠ u := fun h => hna ((congrArg num h).trans hu)
    have nv : y ≠ v := fun h => hnb ((congrArg num h).trans hv)
    rw [show i+n.succ = i+1+n by omega]
    refine ih (.step tr (hp i (by omega)) opt nu nv) (fun t h => hp t (by omega)) ?_ ?_ (w:=w/4) ?_
    · intro k h
      rw [A k (by omega),lower _ h]
      unfold chunk; simp [Nat.add_assoc,Nat.add_comm 1]
    · intro k h
      rw [B k (by omega),lower _ h]
      unfold chunk; simp [Nat.add_assoc,Nat.add_comm 1]
    · rw [numOther _ _ nu,numOther _ _ nv,hu,hv]
      exact rest

abbrev Record (s : Nat) := Word s × Word (s%9) × (Fin (s/9) → Fin rows.length)
noncomputable def sig (U : Hist m) (j : Fin m) (s : Nat) : Record s :=
  (fun i => prev (U i.val) false j, fun i => U i.val j,
    fun i => group (chunk U j (s%9 + i.val*9)))

theorem coordinate {s : Nat} (e : sig U j s = sig W j s) :
    Trace U W j s 1 1 := by
  have p := congrArg Prod.fst e
  have q := congrArg (fun z : Record s => z.2.1) e
  have g := congrArg (fun z : Record s => z.2.2) e
  have hp : ∀ i, i < s → prev (U i) false j = prev (W i) false j :=
    fun i h => congrFun p ⟨i,h⟩
  have step : ∀ k, k ≤ s/9 → Trace U W j (s%9+k*9) 1 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.zero_mul,Nat.add_zero]
      exact parallel (fun i h => ⟨hp i (by omega),congrFun q ⟨i,h⟩⟩) _
    | succ k ih =>
      intro H
      have hg : group (chunk U j (s%9+k*9)) = group (chunk W j (s%9+k*9)) :=
        congrFun g ⟨k,H⟩
      obtain ⟨w,R⟩ := valid hg
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact play (ih (by omega)) (fun i h => hp i (by omega)) (fun _ _ => rfl) (fun _ _ => rfl) R
  have H := step (s/9) (by omega)
  rwa [show s%9+s/9*9=s by omega] at H

theorem compressed {V Ω : Type} {l : Nat → Nat} {M : Model V Ω} {s r : Nat}
    (N : Net M m r l) {X : Hist m} {p q : Sched l} (hs : s < r)
    (a : Hit N X U p s j) (b : Hit N X W q s j)
    (pre : ∀ i, i ≤ s → p i = q i) (post : ∀ i, s < i → i < r → p i ≠ q i)
    (e : sig U j s = sig W j s) : False :=
  collision N hs a b pre post (coordinate e)
#print axioms compressed
end Stack
