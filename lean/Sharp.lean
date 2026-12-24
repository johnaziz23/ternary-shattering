import Main
import Extract
namespace Stack

-- Amplify a strict inequality between integer powers to pay one rounding bit.
theorem room (x : Nat) (n : Nat) :
    (x+n+1)*x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ (x+1)]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (x+1) ih)
    apply Nat.le.intro (k:=(n+1)*x^n)
    rw [Nat.pow_succ]
    grind

theorem amplify {x y : Nat} (h : x < y) (p : 0 < x) :
    2*x^x ≤ y^x := by
  have t := room x (x-1)
  rw [show x+(x-1)+1 = 2*x by omega, Nat.sub_add_cancel p,
    Nat.mul_assoc,← Nat.pow_succ',show (x-1).succ=x by omega] at t
  exact Nat.le_trans t (Nat.pow_le_pow_left h x)

-- The integer test below is exactly c/d < 8/(27*(1 + log₂(77)/9)).
-- It places no fixed-precision cut-off on the leading coefficient.
theorem sharpStable (c d : Nat) (hc : 0 < c)
    (strict : 2^(27*c)*77^(3*c) < 2^(8*d)) :
    ∃ k₀ : Nat, ∀ k n : Nat, k₀ ≤ k → ∀ (G : Graph (Fin n)) (pin : Fin k → Fin n),
      (∀ a, Stable G pin a) → ∃ w : Nat, 2^w ≤ n ∧ c*k^3 ≤ d*w^2 := by
  let x := 2^(27*c)*77^(3*c)
  have px : 0 < x := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have H := amplify strict px
  change 2*x^x ≤ (2^(8*d))^x at H
  have v : x^x = 2^(27*c*x)*77^(3*c*x) := by
    conv => lhs; arg 1; unfold x
    rw [Nat.mul_pow, ← Nat.pow_mul 2 (27*c) x, ← Nat.pow_mul 77 (3*c) x]
  rw [v,← Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_succ'] at H
  have gap : (27*c*x+1) ≤ 8*d*x := by
    have E := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 77))) H
    exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_le E (Nat.pow_lt_pow_right (by decide) lt))
  let a := 8*d*x-(27*c*x+1)
  have L : 27*c*x+1+a = 8*d*x := by unfold a;omega
  have cost : 77^(3*c*x) ≤ 2^a := by
    rw [← L,Nat.pow_add] at H
    exact Nat.le_of_mul_le_mul_left H (Nat.pow_pos (by decide))
  apply shattering a (3*c*x) c d (Nat.mul_pos (Nat.mul_pos (by decide) hc) px) cost
  have l := Nat.mul_lt_mul_of_pos_left
    (show 27*c*x+a < 8*d*x by omega) (Nat.mul_pos (by decide : 0 < 27) hc)
  rw [show 27*c*(9*(3*c*x)+a) = 27*c*(27*c*x+a) by grind,
    show 8*d*(9*(3*c*x)) = 27*c*(8*d*x) by grind]
  exact l
theorem sharp (c d : Nat) (hc : 0 < c)
    (strict : 2^(27*c)*77^(3*c) < 2^(8*d)) :
    ∃ k₀ : Nat, ∀ k n : Nat, k₀ ≤ k → ∀ (G : Graph (Fin n)) (pin : Fin k → Fin n),
      Shattered G pin → ∃ w : Nat, 2^w ≤ n ∧ c*k^3 ≤ d*w^2 := by
  obtain ⟨k₀,h⟩ := sharpStable c d hc strict
  exact ⟨k₀,fun k n hk G pin sh => h k n hk G pin (stable_of_color G pin sh)⟩

-- z = floor(log₂ n). Above the threshold, use at most z pins.
theorem sharpSearch (c d : Nat) (hc : 0 < c)
    (strict : 2^(27*c)*77^(3*c) < 2^(8*d)) :
    ∃ k₀ : Nat, ∀ k n z : Nat, k₀ ≤ k → k ≤ z → 2^z ≤ n → n < 2^(z+1) →
      d*z^2 < c*k^3 → ∀ (G : Graph (Fin n)) [DecidableRel G.adj] (pin : Fin k → Fin n),
      ((finDeck 3).pow k).xs.length ≤ n^2 ∧
      ∃ a, extract G pin = some a ∧ ¬ Stable G pin a := by
  obtain ⟨k₀,h⟩ := sharpStable c d hc strict
  refine ⟨k₀,?_⟩
  intro k n z hk kz lo hi big G inst pin
  refine ⟨candidates (b:=1) (by simpa using kz) lo,search G pin ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨w,hw,le⟩ := h k n hk G pin
    (fun a => Classical.byContradiction (fun hn => no ⟨a,hn⟩))
  have wz : w ≤ z := Nat.le_of_not_lt (fun lt => Nat.not_le_of_lt hi
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) lt) hw))
  exact Nat.not_le_of_lt big (Nat.le_trans le (Nat.mul_le_mul_left d (Nat.pow_le_pow_left wz 2)))

#print axioms sharp
#print axioms sharpSearch
end Stack
